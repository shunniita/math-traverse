module

public import GeometricSine
public import Euler
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace MathTraverse.ArcComparison

open ArcLength CoordinateGeometry GeometricSine Set

noncomputable def trigPoint (θ : ℝ) : Point ℝ := ⟨Real.cos θ, Real.sin θ⟩

private theorem distance_trigPoint (u v : ℝ) :
    distance (trigPoint u) (trigPoint v) = 2 * |Real.sin ((u - v) / 2)| := by
  have hc := Real.cos_sub u v
  have half := Real.cos_two_mul_eq_one_sub ((u - v) / 2)
  rw [show 2 * ((u - v) / 2) = u - v by ring] at half
  have square : distanceSquared (trigPoint u) (trigPoint v) =
      (2 * Real.sin ((u - v) / 2)) ^ 2 := by
    simp only [distanceSquared, trigPoint]
    nlinarith [Real.sin_sq_add_cos_sq u, Real.sin_sq_add_cos_sq v]
  rw [distance, square, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private theorem upperCircle_eq_trigPoint {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    upperCircle t = trigPoint (Real.arccos t) := by
  simp only [upperCircle, trigPoint, Real.cos_arccos ht.1 ht.2, Real.sin_arccos]

private theorem trigPoint_eq_upperCircle {θ : ℝ} (h₀ : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    trigPoint θ = upperCircle (Real.cos θ) := by
  have h := Real.sin_nonneg_of_nonneg_of_le_pi h₀ hπ
  simp only [trigPoint, upperCircle, ← Real.sin_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg h]

private theorem chord_le_arccos_sub {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1)
    (hab : a < b) : distance (upperCircle a) (upperCircle b) ≤ Real.arccos a - Real.arccos b := by
  rw [upperCircle_eq_trigPoint ha, upperCircle_eq_trigPoint hb, distance_trigPoint]
  have h : |Real.sin ((Real.arccos a - Real.arccos b) / 2)| ≤
      |(Real.arccos a - Real.arccos b) / 2| := Real.abs_sin_le_abs
  have hnonneg : 0 ≤ Real.arccos a - Real.arccos b :=
    sub_nonneg.mpr (Real.arccos_le_arccos hab.le)
  rw [abs_of_nonneg (div_nonneg hnonneg (by norm_num))] at h
  linarith

theorem upperArcLength_le_arccos_sub {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1)
    (hab : a < b) : upperArcLength a b ≤ Real.arccos a - Real.arccos b := by
  apply csSup_le ⟨_, chord_length_mem_inscribedLengths upperCircle hab⟩
  intro d hd
  obtain ⟨interior, ordered, rfl⟩ := hd
  exact polygonal_bounded_by_steps upperCircle Real.arccos chord_le_arccos_sub ha hb interior ordered

private theorem cos_mem_quarter {θ : ℝ} (hθ : 0 ≤ θ) (hcap : θ ≤ Real.pi / 2) :
    Real.cos θ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hcap⟩, Real.cos_le_one _⟩

private theorem arc_lower_subdivision (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (hcap : (n : ℝ) * δ ≤ Real.pi / 2) :
    (n : ℝ) * (2 * Real.sin (δ / 2)) ≤ endpointArc (Real.cos ((n : ℝ) * δ)) := by
  induction n with
  | zero => simp [endpointArc]
  | succ n ih =>
    simp only [Nat.cast_succ] at hcap ⊢
    let u := (n : ℝ) * δ
    let v := ((n : ℝ) + 1) * δ
    have hu₀ : 0 ≤ u := mul_nonneg (by positivity) hδ.le
    have step : v - u = δ := by dsimp only [u, v]; ring
    have hv : v ≤ Real.pi / 2 := hcap
    have huv : u < v := by linarith
    have hu := huv.le.trans hv
    have mu := cos_mem_quarter hu₀ hu
    have mv := cos_mem_quarter (hu₀.trans huv.le) hv
    have huπ : u ≤ Real.pi := by linarith [Real.pi_pos]
    have hvπ : v ≤ Real.pi := by linarith [Real.pi_pos]
    have ordered := Real.strictAntiOn_cos ⟨hu₀, huπ⟩ ⟨hu₀.trans huv.le, hvπ⟩ huv
    have lub := (rightQuarter_arc_bounds mv.1 mu.2 ordered).1
    have hchord := chord_le_arc upperCircle ordered lub
    have hδπ : δ / 2 ≤ Real.pi := by linarith [Real.pi_pos]
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hδπ
    rw [← trigPoint_eq_upperCircle (hu₀.trans huv.le) hvπ, ← trigPoint_eq_upperCircle hu₀ huπ,
      distance_trigPoint, step, abs_of_nonneg hsin, ← endpointArc_sub mv.1 mu.2 ordered] at hchord
    have lower := ih hu
    change (n : ℝ) * (2 * Real.sin (δ / 2)) ≤ endpointArc (Real.cos u) at lower
    change ((n : ℝ) + 1) * (2 * Real.sin (δ / 2)) ≤ endpointArc (Real.cos v)
    linarith

theorem endpointArc_cos {θ : ℝ} (h₀ : 0 ≤ θ) (hcap : θ ≤ Real.pi / 2) :
    endpointArc (Real.cos θ) = θ := by
  rcases h₀.lt_or_eq with positive | he
  · have mq := cos_mem_quarter h₀ hcap
    have hq : Real.cos θ < 1 := by
      have h := Real.strictAntiOn_cos
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨h₀, by linarith [Real.pi_pos]⟩ positive
      simpa only [Real.cos_zero] using h
    have upper := upperArcLength_le_arccos_sub
      ⟨by linarith [mq.1], mq.2⟩ (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num) hq
    rw [Real.arccos_cos h₀ (by linarith [Real.pi_pos]), Real.arccos_one, sub_zero] at upper
    apply le_antisymm
    · simpa only [endpointArc, ite_eq_left hq] using upper
    · by_contra! hshort
      let gap := θ - endpointArc (Real.cos θ)
      have gapPos : 0 < gap := sub_pos.mpr hshort
      obtain ⟨n, hn⟩ := exists_nat_gt (θ ^ 3 / gap)
      let m : ℝ := (n + 1 : ℕ)
      have hm : 0 < m := by dsimp only [m]; positivity
      have hm₁ : 1 ≤ m := by dsimp only [m]; norm_cast; omega
      have hlarge : θ ^ 3 / gap < m := hn.trans_le (by dsimp only [m]; norm_cast; omega)
      let δ := θ / m
      have hδ : 0 < δ := div_pos positive hm
      have hscaled : m * δ = θ := by
        simpa only [mul_comm] using (eq_div_iff hm.ne').mp (rfl : δ = θ / m)
      have hδθ : δ ≤ θ := (div_le_iff₀ hm).mpr (by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr hm₁)])
      have hsin : δ - δ ^ 3 ≤ 2 * Real.sin (δ / 2) := by
        have δ₀ : 0 ≤ δ / 2 := by positivity
        have δ₁ : δ / 2 ≤ 1 := by linarith [Real.pi_le_four]
        have err := (abs_le.mp (Real.sin_bound (by rwa [abs_of_nonneg δ₀] : |δ / 2| ≤ 1))).1
        rw [abs_of_nonneg δ₀] at err
        have power : (δ / 2) ^ 5 ≤ (δ / 2) ^ 3 := calc
          _ = (δ / 2) ^ 3 * (δ / 2) ^ 2 := by ring
          _ ≤ (δ / 2) ^ 3 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ δ₀ δ₁) (pow_nonneg δ₀ 3)
          _ = _ := mul_one _
        nlinarith [pow_nonneg hδ.le 3]
      have hmesh := arc_lower_subdivision δ hδ (n + 1) (by
        change m * δ ≤ Real.pi / 2
        rw [hscaled]
        exact hcap)
      change m * (2 * Real.sin (δ / 2)) ≤ endpointArc (Real.cos (m * δ)) at hmesh
      rw [hscaled] at hmesh
      have lower := (mul_le_mul_of_nonneg_left hsin hm.le).trans hmesh
      have scaledBound : m * (δ - δ ^ 3) = θ - θ * δ ^ 2 := by
        calc
          _ = m * δ - (m * δ) * δ ^ 2 := by ring
          _ = _ := by rw [hscaled]
      rw [scaledBound] at lower
      have err : θ * δ ^ 2 ≤ θ ^ 2 * δ := by
        calc
          _ = (θ * δ) * δ := by ring
          _ ≤ (θ * δ) * θ := mul_le_mul_of_nonneg_left hδθ (mul_nonneg h₀ hδ.le)
          _ = _ := by ring
      have errSmall : θ ^ 2 * δ < gap := by
        change θ ^ 2 * (θ / m) < gap
        rw [← mul_div_assoc, ← pow_succ]
        exact (div_lt_iff₀ hm).mpr (by
          simpa only [mul_comm gap m] using (div_lt_iff₀ gapPos).mp hlarge)
      have contradiction := err.trans_lt errSmall
      dsimp only [gap] at contradiction
      linarith
  · rw [← he, Real.cos_zero]
    simp [endpointArc]

theorem geometricPi_eq_realPi : geometricPi = Real.pi := by
  have h := endpointArc_cos (θ := Real.pi / 2) (by positivity) le_rfl
  rw [Real.cos_pi_div_two] at h
  simp only [endpointArc, ite_eq_left (by norm_num : (0 : ℝ) < 1)] at h
  rw [geometricPi_eq_twice_quarter, h]
  ring

theorem geometricSine_eq_sin_of_mem_quarter {x : ℝ} (h₀ : 0 ≤ x) (hcap : x ≤ Real.pi / 2) :
    geometricSine x = Real.sin x := by
  have ex : ∃ t ∈ Icc (0 : ℝ) 1, endpointArc t = x :=
    ⟨Real.cos x, cos_mem_quarter h₀ hcap, endpointArc_cos h₀ hcap⟩
  have hs := Classical.choose_spec ex
  have unique := parameter_unique hs.1 (cos_mem_quarter h₀ hcap) (hs.2.trans (endpointArc_cos h₀ hcap).symm)
  rw [geometricSine, ite_eq_right h₀.not_gt, positiveSine, dite_eq_left ex, unique,
    ← trigPoint_eq_upperCircle h₀ (by linarith [Real.pi_pos])]
  rfl

theorem geometricSine_eq_sin {x : ℝ} (h : |x| ≤ Real.pi / 2) : geometricSine x = Real.sin x := by
  by_cases h₀ : 0 ≤ x
  · exact geometricSine_eq_sin_of_mem_quarter h₀ ((le_abs_self x).trans h)
  · have negative := lt_of_not_ge h₀
    have positive := neg_pos.mpr negative
    have he := geometricSine_eq_sin_of_mem_quarter positive.le ((neg_le_abs x).trans h)
    rw [geometricSine, ite_eq_right positive.not_gt] at he
    rw [geometricSine, ite_eq_left negative, he, Real.sin_neg, neg_neg]

theorem endpointArc_cos_upper {θ : ℝ} (h₀ : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    endpointArc (Real.cos θ) = θ := by
  by_cases hcap : θ ≤ Real.pi / 2
  · exact endpointArc_cos h₀ hcap
  · let u := Real.pi - θ
    have hu₀ : 0 ≤ u := sub_nonneg.mpr hπ
    have hu : u ≤ Real.pi / 2 := by dsimp only [u]; linarith
    have mem := cos_mem_quarter hu₀ hu
    have step : -Real.cos u = Real.cos θ := by
      unfold u
      rw [Real.cos_pi_sub, neg_neg]
    rw [← step, endpointArc_neg mem.1 mem.2, endpointArc_cos hu₀ hu, geometricPi_eq_realPi]
    dsimp only [u]
    ring

theorem trigPoint_at_upper_length {θ : ℝ} (h₀ : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    OnUpperSemicircleAtLength θ (trigPoint θ) :=
  ⟨Real.cos θ, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, endpointArc_cos_upper h₀ hπ,
    trigPoint_eq_upperCircle h₀ hπ⟩

theorem sin_le_angle_le_tan {x : ℝ} (hx : 0 < x) (hcap : x < Real.pi / 2) :
    Real.sin x ≤ x ∧ x ≤ Real.tan x := by
  have quarter := endpointArc_cos (θ := Real.pi / 2) (by positivity) le_rfl
  rw [Real.cos_pi_div_two] at quarter
  have h := sin_arc_tan_bounds hx (quarter.symm ▸ hcap)
    (trigPoint_at_upper_length hx.le (by linarith [Real.pi_pos]))
  simpa only [trigPoint, Real.tan_eq_sin_div_cos] using h

theorem upperArcLength_eq_arccos_sub {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1)
    (hab : a < b) : upperArcLength a b = Real.arccos a - Real.arccos b := by
  have arc {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : endpointArc t = Real.arccos t := by
    simpa only [Real.cos_arccos ht.1 ht.2] using
      endpointArc_cos_upper (Real.arccos_nonneg t) (Real.arccos_le_pi t)
  rw [← endpointArc_sub_upper ha.1 hb.2 hab, arc ha, arc hb]

theorem upperArcLength_tangent_chord_bounds {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1)
    (hb : b ∈ Icc (-1 : ℝ) 1) (hab : a < b) (hcap : Real.arccos a - Real.arccos b ≤ Real.pi / 2) :
    let half := (Real.arccos a - Real.arccos b) / 2
    upperArcLength a b ≤ 2 * Real.tan half ∧
      2 * Real.tan half ≤ Real.sqrt 2 * distance (upperCircle a) (upperCircle b) := by
  dsimp only
  let half := (Real.arccos a - Real.arccos b) / 2
  have angleOrder := Real.strictAntiOn_arccos ha hb hab
  have h₀ : 0 < half := by dsimp only [half]; linarith
  have h₁ : half ≤ Real.pi / 4 := by dsimp only [half]; linarith
  have h₂ : half < Real.pi / 2 := by linarith [Real.pi_pos]
  have bound := (sin_le_angle_le_tan h₀ h₂).2
  constructor
  · rw [upperArcLength_eq_arccos_sub ha hb hab]
    change _ ≤ 2 * Real.tan half
    dsimp only [half] at bound ⊢
    linarith
  · change 2 * Real.tan half ≤ _
    have sin₀ : 0 ≤ Real.sin half := Real.sin_nonneg_of_nonneg_of_le_pi h₀.le (by linarith [Real.pi_pos])
    have cos₀ : 0 < Real.cos half := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h₂⟩
    have sqrt₀ : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have cosBound := Real.cos_le_cos_of_nonneg_of_le_pi h₀.le (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi) h₁
    rw [Real.cos_pi_div_four] at cosBound
    have sqrtBound : 1 ≤ Real.sqrt 2 * Real.cos half := by
      have scaled := mul_le_mul_of_nonneg_left cosBound sqrt₀
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [upperCircle_eq_trigPoint ha, upperCircle_eq_trigPoint hb, distance_trigPoint,
      show (Real.arccos a - Real.arccos b) / 2 = half by rfl, abs_of_nonneg sin₀,
      Real.tan_eq_sin_div_cos, ← mul_div_assoc]
    exact (div_le_iff₀ cos₀).mpr (by nlinarith [mul_le_mul_of_nonneg_right sqrtBound sin₀])

private theorem tangent_endpoint (u mid half : ℝ) (h₀ : 0 ≤ half) (h₁ : half < Real.pi / 2)
    (offset : |u - mid| = half) :
    let q : Point ℝ := ⟨Real.cos mid / Real.cos half, Real.sin mid / Real.cos half⟩
    dotAt (trigPoint u) ⟨0, 0⟩ q = 0 ∧ distance (trigPoint u) q = Real.tan half := by
  dsimp only
  let origin : Point ℝ := ⟨0, 0⟩
  let q : Point ℝ := ⟨Real.cos mid / Real.cos half, Real.sin mid / Real.cos half⟩
  have cos₀ : 0 < Real.cos half := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h₁⟩
  have angle : Real.cos (u - mid) = Real.cos half := by rw [← Real.cos_abs (u - mid), offset]
  have dot : dotAt origin (trigPoint u) q = 1 := by
    simp only [dotAt, origin, trigPoint, q, sub_zero, ← mul_div_assoc, ← add_div,
      ← Real.cos_sub, angle, div_self cos₀.ne']
  have unit : distanceSquared origin (trigPoint u) = 1 := by
    simpa only [distanceSquared, origin, trigPoint, sub_zero, add_comm] using Real.sin_sq_add_cos_sq u
  have ortho : dotAt (trigPoint u) origin q = 0 := by
    unfold dotAt trigPoint origin at dot ⊢
    dsimp only at dot ⊢
    nlinarith [Real.sin_sq_add_cos_sq u]
  have radius : distanceSquared origin q = (1 / Real.cos half) ^ 2 := by
    simp only [distanceSquared, origin, q, sub_zero, div_pow, ← add_div, one_pow]
    rw [add_comm (Real.cos mid ^ 2), Real.sin_sq_add_cos_sq]
  have square : distance (trigPoint u) q ^ 2 = Real.tan half ^ 2 := by
    rw [distance_sq, distanceSquared_sub_dot (trigPoint u) origin q, unit, radius, dot, Real.tan_eq_sin_div_cos]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq half]
  have tan₀ : 0 ≤ Real.tan half := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h₀ (by linarith [Real.pi_pos])) cos₀.le
  have h := congrArg Real.sqrt square
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (distance_nonneg _ _), abs_of_nonneg tan₀] at h
  exact ⟨ortho, h⟩

theorem upperArcLength_le_tangent_segments {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1)
    (hb : b ∈ Icc (-1 : ℝ) 1) (hab : a < b) (hcap : Real.arccos a - Real.arccos b ≤ Real.pi / 2) :
    ∃ q : Point ℝ,
      dotAt (upperCircle a) ⟨0, 0⟩ q = 0 ∧ dotAt (upperCircle b) ⟨0, 0⟩ q = 0 ∧
      distance (upperCircle a) q = distance q (upperCircle b) ∧
      upperArcLength a b ≤ distance (upperCircle a) q + distance q (upperCircle b) ∧
      distance (upperCircle a) q + distance q (upperCircle b) ≤
        Real.sqrt 2 * distance (upperCircle a) (upperCircle b) := by
  let mid := (Real.arccos a + Real.arccos b) / 2
  let half := (Real.arccos a - Real.arccos b) / 2
  have order := Real.arccos_le_arccos hab.le
  have half₀ : 0 ≤ half := by dsimp only [half]; linarith
  have half₁ : half < Real.pi / 2 := by dsimp only [half]; linarith [Real.pi_pos]
  have leftOffset : Real.arccos a - mid = half := by dsimp only [mid, half]; ring
  have rightOffset : Real.arccos b - mid = -half := by dsimp only [mid, half]; ring
  have left := tangent_endpoint (Real.arccos a) mid half half₀ half₁
    (by rw [leftOffset, abs_of_nonneg half₀])
  have right := tangent_endpoint (Real.arccos b) mid half half₀ half₁
    (by rw [rightOffset, abs_neg, abs_of_nonneg half₀])
  obtain ⟨lo, hi⟩ := upperArcLength_tangent_chord_bounds ha hb hab hcap
  rw [← upperCircle_eq_trigPoint ha] at left
  rw [← upperCircle_eq_trigPoint hb] at right
  refine ⟨_, left.1, right.1, ?_, ?_, ?_⟩
  · rw [distance_comm _ (upperCircle b), left.2, right.2]
  · rw [distance_comm _ (upperCircle b), left.2, right.2, ← two_mul]
    exact lo
  · rw [distance_comm _ (upperCircle b), left.2, right.2, ← two_mul]
    exact hi

noncomputable def fullTurns (θ : ℝ) : ℤ := ⌊(θ + geometricPi) / (2 * geometricPi)⌋

noncomputable def principalAngle (θ : ℝ) : ℝ := θ - (fullTurns θ : ℝ) * (2 * geometricPi)

theorem principalAngle_bounds (θ : ℝ) : principalAngle θ ∈ Ico (-geometricPi) geometricPi := by
  have period : 0 < 2 * geometricPi := by rw [geometricPi_eq_realPi]; positivity
  have lo : (fullTurns θ : ℝ) ≤ (θ + geometricPi) / (2 * geometricPi) := Int.floor_le _
  have hi : (θ + geometricPi) / (2 * geometricPi) < (fullTurns θ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ period] at lo
  rw [div_lt_iff₀ period] at hi
  unfold principalAngle
  exact ⟨by linarith, by linarith⟩

theorem trigPoint_principalAngle (θ : ℝ) : trigPoint (principalAngle θ) = trigPoint θ := by
  simp only [trigPoint, principalAngle, geometricPi_eq_realPi,
    Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

def OnCircleAtArc (θ : ℝ) (p : Point ℝ) : Prop :=
  ∃ q, OnUpperSemicircleAtLength |principalAngle θ| q ∧
    p = if principalAngle θ < 0 then ⟨q.x, -q.y⟩ else q

theorem circlePoint_at_arc_iff_trigPoint (θ : ℝ) (p : Point ℝ) :
    OnCircleAtArc θ p ↔ p = trigPoint θ := by
  let t := principalAngle θ
  have ht := principalAngle_bounds θ
  have hsize : |t| ≤ Real.pi := by
    rw [← geometricPi_eq_realPi]
    exact abs_le.mpr ⟨ht.1, ht.2.le⟩
  have upper := trigPoint_at_upper_length (abs_nonneg t) hsize
  have reflected : (if t < 0 then ⟨(trigPoint |t|).x, -(trigPoint |t|).y⟩ else trigPoint |t|) =
      trigPoint θ := by
    rw [← trigPoint_principalAngle θ]
    change (if t < 0 then ⟨(trigPoint |t|).x, -(trigPoint |t|).y⟩ else trigPoint |t|) =
      trigPoint t
    by_cases h : t < 0
    · simp only [ite_eq_left h, abs_of_neg h, trigPoint, Real.cos_neg, Real.sin_neg, neg_neg]
    · simp only [ite_eq_right h, abs_of_nonneg (le_of_not_gt h)]
  constructor
  · intro ⟨q, hq, loc⟩
    rw [upper_point_unique hq upper] at loc
    exact loc.trans reflected
  · intro he
    exact ⟨_, upper, he.trans reflected.symm⟩

theorem circlePoint_at_arc_periodic (θ : ℝ) (p : Point ℝ) :
    OnCircleAtArc (θ + 2 * geometricPi) p ↔ OnCircleAtArc θ p := by
  simp only [circlePoint_at_arc_iff_trigPoint, geometricPi_eq_realPi, trigPoint,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem euler_formula_from_arc {θ : ℝ} {p : Point ℝ} (h : OnCircleAtArc θ p) :
    Complex.exp ((θ : ℂ) * Complex.I) = (p.x : ℂ) + (p.y : ℂ) * Complex.I := by
  rw [(circlePoint_at_arc_iff_trigPoint θ p).mp h]
  exact Euler.euler_formula θ

theorem euler_identity_from_semicircle :
    Complex.exp ((geometricPi : ℂ) * Complex.I) + 1 = 0 := by
  have pi₀ : 0 ≤ geometricPi := geometricPi_eq_realPi.symm ▸ Real.pi_pos.le
  have point := (half_turn_point (trigPoint geometricPi)).mp
    (trigPoint_at_upper_length pi₀ geometricPi_eq_realPi.le)
  have cosAtPi : Real.cos geometricPi = -1 := congrArg Point.x point
  have sinAtPi : Real.sin geometricPi = 0 := congrArg Point.y point
  rw [Euler.euler_formula, cosAtPi, sinAtPi]
  simp

end MathTraverse.ArcComparison
