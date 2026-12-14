module

public import ArcLength
public import FunctionLimits

@[expose] public section

namespace MathTraverse.GeometricSine

open ArcLength CoordinateGeometry Filter Set
open scoped Topology

noncomputable def endpointArc (t : ℝ) : ℝ :=
  if t < 1 then upperArcLength t 1 else 0

theorem endpointArc_sub_upper {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    endpointArc a - endpointArc b = upperArcLength a b := by
  rcases hb.lt_or_eq with h | rfl
  · have left := upperArc_isLUB ha hb hab
    have right := upperArc_isLUB (ha.trans hab.le) le_rfl h
    have whole := upperArc_isLUB ha le_rfl (hab.trans h)
    have joined := arc_additive upperCircle hab h whole left right
    simp only [endpointArc, ite_eq_left h, ite_eq_left (hab.trans h)]
    linarith
  · simp [endpointArc, hab]

theorem endpointArc_sub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    endpointArc a - endpointArc b = upperArcLength a b :=
  endpointArc_sub_upper (by linarith) hb hab

theorem endpointArc_neg {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    endpointArc (-t) = geometricPi - endpointArc t := by
  have half : geometricPi = 2 * endpointArc 0 := by
    simpa [endpointArc] using geometricPi_eq_twice_quarter
  rcases ht₀.lt_or_eq with positive | he
  · have left := endpointArc_sub_upper (a := -t) (b := 0) (by linarith) (by norm_num) (by linarith)
    have right := endpointArc_sub (a := 0) (b := t) le_rfl ht₁ positive
    have sides : upperArcLength (-t) 0 = upperArcLength 0 t := by
      unfold upperArcLength
      rw [inscribedLengths_reflection (-t) 0, neg_zero, neg_neg]
    rw [sides] at left
    linarith
  · rw [← he, neg_zero]
    linarith

theorem endpointArc_strictAnti_upper : StrictAntiOn endpointArc (Icc (-1 : ℝ) 1) := by
  intro a ha b hb hab
  have hl := upperArc_isLUB ha.1 hb.2 hab
  have lower := chord_le_arc upperCircle hab hl
  have hpoints : upperCircle a ≠ upperCircle b := by
    intro he
    exact hab.ne (congrArg Point.x he)
  have positive := distance_pos hpoints
  have h := positive.trans_le lower
  rw [← endpointArc_sub_upper ha.1 hb.2 hab] at h
  linarith

theorem endpointArc_strictAnti : StrictAntiOn endpointArc (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  exact endpointArc_strictAnti_upper ⟨by linarith [ha.1], ha.2⟩ ⟨by linarith [hb.1], hb.2⟩ hab

def OnUpperSemicircleAtLength (length : ℝ) (p : Point ℝ) : Prop :=
  ∃ t ∈ Icc (-1 : ℝ) 1, endpointArc t = length ∧ p = upperCircle t

theorem sin_arc_tan_bounds {x : ℝ} {p : Point ℝ}
    (hx : 0 < x) (hcap : x < endpointArc 0) (position : OnUpperSemicircleAtLength x p) :
    p.y ≤ x ∧ x ≤ p.y / p.x := by
  obtain ⟨t, ht, hlen, rfl⟩ := position
  have ht₀ : 0 < t := by
    by_contra! nonpos
    have h₀ : (0 : ℝ) ∈ Icc (-1) 1 := by norm_num
    have order := endpointArc_strictAnti_upper.antitoneOn ht h₀ nonpos
    rw [hlen] at order
    exact (not_le_of_gt hcap) order
  have ht₁ : t < 1 := by
    rcases ht.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hlen
      simp [endpointArc] at hlen
      linarith
  have length : upperArcLength t 1 = x := by simpa [endpointArc, ht₁] using hlen
  have lower := (height_arc_bounds ht₀.le ht₁).1
  have upper := rightQuarter_arc_tangent_bound ht₀ ht₁
  rw [length] at lower upper
  exact ⟨lower, upper⟩

theorem upper_point_unique {length : ℝ} {p q : Point ℝ}
    (hp : OnUpperSemicircleAtLength length p) (hq : OnUpperSemicircleAtLength length q) : p = q := by
  obtain ⟨a, ha, hlen, rfl⟩ := hp
  obtain ⟨b, hb, hlen', rfl⟩ := hq
  rw [endpointArc_strictAnti_upper.injOn ha hb (hlen.trans hlen'.symm)]

theorem half_turn_point (p : Point ℝ) :
    OnUpperSemicircleAtLength geometricPi p ↔ p = ⟨-1, 0⟩ := by
  have start : endpointArc (-1) = geometricPi := by
    simp [endpointArc, geometricPi]
  have point : upperCircle (-1) = ⟨-1, 0⟩ := by norm_num [upperCircle]
  constructor
  · intro ⟨t, ht, length, loc⟩
    rcases ht.1.lt_or_eq with interior | endParam
    · have short := endpointArc_strictAnti_upper (show (-1 : ℝ) ∈ Icc (-1) 1 by norm_num) ht interior
      rw [start, length] at short
      exact False.elim (lt_irrefl _ short)
    · rw [← endParam] at loc
      exact loc.trans point
  · intro h
    exact ⟨-1, by norm_num, start, h.trans point.symm⟩

private theorem endpointArc_variation {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |endpointArc a - endpointArc b| ≤ |a - b| + |(upperCircle a).y - (upperCircle b).y| := by
  have inOrder {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
      |endpointArc s - endpointArc t| ≤ |s - t| + |(upperCircle s).y - (upperCircle t).y| := by
    have hanti := endpointArc_strictAnti hs ht hst
    rw [abs_of_nonneg (sub_nonneg.mpr hanti.le), endpointArc_sub hs.1 ht.2 hst,
      abs_of_nonpos (sub_nonpos.mpr hst.le), neg_sub]
    exact (rightQuarter_arc_bounds hs.1 ht.2 hst).2.trans
      (add_le_add_right (le_abs_self _) _)
  rcases lt_trichotomy a b with h | rfl | h
  · exact inOrder ha hb h
  · simp
  · simpa only [abs_sub_comm] using inOrder hb ha h

theorem endpointArc_continuous : ContinuousOn endpointArc (Icc (0 : ℝ) 1) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hcont : ContinuousAt (fun u : ℝ => (upperCircle u).y) t :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_id.pow 2))
  obtain ⟨δ, hδ, close⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
  refine ⟨min δ (ε / 2), lt_min hδ (by linarith), ?_⟩
  intro a ha hnear
  have hy := close (hnear.trans_le (min_le_left _ _))
  have hx := hnear.trans_le (min_le_right _ _)
  rw [Real.dist_eq] at hy hx ⊢
  exact (endpointArc_variation ha ht).trans_lt (by linarith)

theorem parameter_exists (x : ℝ) (hx : 0 ≤ x) (hmax : x ≤ endpointArc 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, endpointArc t = x := by
  have upper : -x ≤ -endpointArc 1 := by simpa [endpointArc] using hx
  obtain ⟨t, inside, value⟩ := Limits.intermediate_value_on_closed_interval
    (by norm_num : (0 : ℝ) ≤ 1) endpointArc_continuous.neg (neg_le_neg hmax) upper
  exact ⟨t, inside, neg_injective value⟩

theorem parameter_unique {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h : endpointArc a = endpointArc b) : a = b :=
  endpointArc_strictAnti.injOn ha hb h

noncomputable def positiveSine (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ t ∈ Icc (0 : ℝ) 1, endpointArc t = x then
    (upperCircle (Classical.choose h)).y
  else 0

noncomputable def geometricSine (x : ℝ) : ℝ :=
  if x < 0 then -positiveSine (-x) else positiveSine x

theorem sine_ratio_bounds {x : ℝ} (hx : 0 < x) (hmax : x ≤ endpointArc 0) :
    1 / (1 + x) ≤ positiveSine x / x ∧ positiveSine x / x ≤ 1 := by
  let ex := parameter_exists x hx.le hmax
  rw [positiveSine, dite_eq_left ex]
  let t := Classical.choose ex
  have hspec : t ∈ Icc (0 : ℝ) 1 ∧ endpointArc t = x := Classical.choose_spec ex
  have ht₁ : t < 1 := by
    rcases hspec.1.2.lt_or_eq with h | h
    · exact h
    · have hz := hspec.2
      rw [h] at hz
      simp [endpointArc] at hz
      linarith
  have hx' : upperArcLength t 1 = x := by
    simpa [endpointArc, ht₁] using hspec.2
  obtain ⟨lower, upper⟩ := height_arc_bounds hspec.1.1 ht₁
  rw [hx'] at lower upper
  have hpos : 0 ≤ (upperCircle t).y := Real.sqrt_nonneg _
  have hprod : 0 ≤ (upperCircle t).y * (x - (upperCircle t).y) :=
    mul_nonneg hpos (sub_nonneg.mpr lower)
  refine ⟨(div_le_div_iff₀ (by linarith : 0 < 1 + x) hx).mpr (by nlinarith),
    (div_le_one₀ hx).mpr lower⟩

theorem sine_div_limit : Tendsto (fun x : ℝ => geometricSine x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have maxPos : 0 < endpointArc 0 := by
    have h := (height_arc_bounds le_rfl (by norm_num : (0 : ℝ) < 1)).1
    norm_num [upperCircle] at h
    simp only [endpointArc, ite_eq_left (by norm_num : (0 : ℝ) < 1)]
    linarith
  have lowerContinuous : ContinuousAt (fun x : ℝ => 1 / (1 + |x|)) 0 :=
    continuousAt_const.div (continuousAt_const.add continuous_abs.continuousAt) (by simp)
  have lowerLimit : Tendsto (fun x : ℝ => 1 / (1 + |x|)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa using lowerContinuous.tendsto.mono_left nhdsWithin_le_nhds
  have near : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), x ∈ Metric.ball 0 (endpointArc 0) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ maxPos)
  have excludesZero : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), x ∈ ({0} : Set ℝ)ᶜ := by
    have h : ({0}ᶜ : Set ℝ) ∈ 𝓝[≠] (0 : ℝ) := self_mem_nhdsWithin
    exact h
  have bounds : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ),
      1 / (1 + |x|) ≤ geometricSine x / x ∧ geometricSine x / x ≤ 1 :=
    (near.and excludesZero).mono fun x h => by
      have hclose : |x| < endpointArc 0 := by simpa [Metric.mem_ball, Real.dist_eq] using h.1
      have hne : x ≠ 0 := h.2
      have hb := sine_ratio_bounds (abs_pos.mpr hne) hclose.le
      rcases lt_or_gt_of_ne hne with negative | positive
      · rw [abs_of_neg negative] at hb
        rw [geometricSine, ite_eq_left negative, abs_of_neg negative]
        simpa only [neg_div, div_neg] using hb
      · simpa only [geometricSine, ite_eq_right (not_lt_of_gt positive),
          abs_of_nonneg positive.le] using hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lowerLimit tendsto_const_nhds
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

theorem sine_div_limit_eps_delta : Limits.FunctionLimit univ (fun x => geometricSine x / x) 0 1 := by
  rw [Limits.functionLimit_iff_tendsto, ← compl_eq_univ_sdiff]
  exact sine_div_limit

end MathTraverse.GeometricSine
