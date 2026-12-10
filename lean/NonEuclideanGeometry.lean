module

public import SpatialGeometry
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace MathTraverse.NonEuclideanGeometry

open Filter MeasureTheory Real Set
open scoped ComplexConjugate Interval Topology

theorem spherical_octant_angles :
    let e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
    let tangent (i j : Fin 3) := e j - inner ℝ (e i) (e j) • e i
    InnerProductGeometry.angle (tangent 0 1) (tangent 0 2) = π / 2 ∧
      InnerProductGeometry.angle (tangent 1 2) (tangent 1 0) = π / 2 ∧
      InnerProductGeometry.angle (tangent 2 0) (tangent 2 1) = π / 2 := by
  let e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  have orthogonal {i j : Fin 3} (different : i ≠ j) : inner ℝ (e i) (e j) = 0 :=
    EuclideanSpace.orthonormal_single.2 different
  have vertex {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      InnerProductGeometry.angle (e j - inner ℝ (e i) (e j) • e i)
        (e k - inner ℝ (e i) (e k) • e i) = π / 2 := by
    rw [orthogonal ij, orthogonal ik, zero_smul, sub_zero, sub_zero]
    exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp (orthogonal jk)
  exact ⟨vertex (by decide) (by decide) (by decide), vertex (by decide) (by decide) (by decide),
    vertex (by decide) (by decide) (by decide)⟩

theorem spherical_octant_exterior_equals_remote_interior :
    let e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
    let tangent (i j : Fin 3) := e j - inner ℝ (e i) (e j) • e i
    InnerProductGeometry.angle (-(tangent 0 1)) (tangent 0 2) =
      InnerProductGeometry.angle (tangent 1 2) (tangent 1 0) := by
  intro e tangent
  rw [InnerProductGeometry.angle_neg_left, spherical_octant_angles.1, spherical_octant_angles.2.1]
  ring

theorem disk_boundary_orthogonality {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {point center : V} {r : ℝ} (unit : ‖point‖ ^ 2 = 1) (circle : ‖point - center‖ ^ 2 = r ^ 2) :
    inner ℝ point (point - center) = 0 ↔ ‖center‖ ^ 2 = 1 + r ^ 2 := by
  have distance := norm_sub_sq_real point center
  rw [unit, circle] at distance
  rw [inner_sub_right, real_inner_self_eq_norm_sq, unit]
  constructor <;> intro h <;> linarith

theorem disk_orthogonal_circle_center_iff (p o : ℂ) :
    Complex.normSq (p - o) = Complex.normSq o - 1 ↔
      p.re * o.re + p.im * o.im = (1 + Complex.normSq p) / 2 := by
  rw [Complex.normSq_sub]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  constructor <;> intro eq <;> linarith

theorem disk_two_points_unique_orthogonal_circle_center {p q : ℂ}
    (noncollinear : p.re * q.im - q.re * p.im ≠ 0) :
    ∃! o : ℂ, Complex.normSq (p - o) = Complex.normSq o - 1 ∧
      Complex.normSq (q - o) = Complex.normSq o - 1 := by
  let d := p.re * q.im - q.re * p.im
  let P := (1 + Complex.normSq p) / 2
  let Q := (1 + Complex.normSq q) / 2
  let o : ℂ := ⟨(P * q.im - Q * p.im) / d, (p.re * Q - q.re * P) / d⟩
  refine ⟨o, ⟨(disk_orthogonal_circle_center_iff p o).mpr ?_, (disk_orthogonal_circle_center_iff q o).mpr ?_⟩, ?_⟩
  · change p.re * ((P * q.im - Q * p.im) / d) + p.im * ((p.re * Q - q.re * P) / d) = P
    field_simp [show d ≠ 0 from noncollinear]
    dsimp [d]
    ring
  · change q.re * ((P * q.im - Q * p.im) / d) + q.im * ((p.re * Q - q.re * P) / d) = Q
    field_simp [show d ≠ 0 from noncollinear]
    dsimp [d]
    ring
  · rintro c ⟨first, second⟩
    have firstEq : p.re * c.re + p.im * c.im = P := (disk_orthogonal_circle_center_iff p c).mp first
    have secondEq : q.re * c.re + q.im * c.im = Q := (disk_orthogonal_circle_center_iff q c).mp second
    apply Complex.ext
    · apply (eq_div_iff noncollinear).mpr
      linear_combination q.im * firstEq - p.im * secondEq
    · apply (eq_div_iff noncollinear).mpr
      linear_combination p.re * secondEq - q.re * firstEq

theorem orthogonal_circle_center_outside_disk {p o : ℂ} (inside : Complex.normSq p < 1)
    (onCircle : Complex.normSq (p - o) = Complex.normSq o - 1) : 1 < Complex.normSq o := by
  have distinct : p - o ≠ 0 := by
    intro equal
    rw [equal, Complex.normSq_zero, ← sub_eq_zero.mp equal] at onCircle
    linarith
  rw [← sub_pos, ← onCircle]
  exact Complex.normSq_pos.mpr distinct

private theorem exists_real_multiple_of_collinear {p q : ℂ} (hp : p ≠ 0)
    (collinear : p.re * q.im - q.re * p.im = 0) : ∃ t : ℝ, q = (t : ℂ) * p := by
  by_cases reZero : p.re = 0
  · have imNonzero : p.im ≠ 0 := by
      intro imZero
      exact hp (Complex.ext (by simp [reZero]) (by simp [imZero]))
    have qReZero : q.re = 0 := by simpa [reZero, imNonzero] using collinear
    refine ⟨q.im / p.im, Complex.ext ?_ ?_⟩
    · simp [Complex.mul_re, reZero, qReZero]
    · simp [Complex.mul_im, imNonzero]
  · refine ⟨q.re / p.re, Complex.ext ?_ ?_⟩
    · simp [Complex.mul_re, reZero]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      calc
        q.im = (q.re * p.im) / p.re := (eq_div_iff reZero).mpr (by linear_combination collinear)
        _ = q.re / p.re * p.im := by ring

theorem disk_collinear_points_no_orthogonal_circle {p q : ℂ} (distinct : p ≠ q)
    (hp : Complex.normSq p < 1) (hq : Complex.normSq q < 1)
    (collinear : p.re * q.im - q.re * p.im = 0) :
    ¬ ∃ o : ℂ, Complex.normSq (p - o) = Complex.normSq o - 1 ∧ Complex.normSq (q - o) = Complex.normSq o - 1 := by
  rintro ⟨o, first, second⟩
  have pEquation := (disk_orthogonal_circle_center_iff p o).mp first
  by_cases pZero : p = 0
  · norm_num [pZero] at pEquation
  obtain ⟨t, relation⟩ := exists_real_multiple_of_collinear pZero collinear
  have qNorm : Complex.normSq q = t ^ 2 * Complex.normSq p := by
    rw [relation, Complex.normSq_mul]
    simp [Complex.normSq_apply, pow_two]
  have qEquation := (disk_orthogonal_circle_center_iff q o).mp second
  rw [qNorm, relation] at qEquation
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero] at qEquation
  have factored : (t - 1) * (t * Complex.normSq p - 1) = 0 := by
    linear_combination 2 * t * pEquation - 2 * qEquation
  rcases mul_eq_zero.mp factored with one | other
  · rw [sub_eq_zero.mp one, Complex.ofReal_one, one_mul] at relation
    exact distinct relation.symm
  · have inverse : t * Complex.normSq p = 1 := sub_eq_zero.mp other
    have reduced : Complex.normSq q = t := by
      rw [qNorm, pow_two, mul_assoc, inverse, mul_one]
    have tPositive : 0 < t := by
      by_contra! nonpos
      linarith [mul_nonpos_of_nonpos_of_nonneg nonpos (Complex.normSq_nonneg p)]
    rw [reduced] at hq
    nlinarith [mul_lt_mul_of_pos_left hp tPositive]

theorem disk_radial_length {r : ℝ} (nonneg : 0 ≤ r) (inside : r < 1) :
    (∫ x in (0 : ℝ)..r, 2 / (1 - x ^ 2)) = log (1 + r) - log (1 - r) := by
  have denoms (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) r) : 1 + x ≠ 0 ∧ 1 - x ≠ 0 := by
    rw [uIcc_of_le nonneg] at hx
    exact ⟨(by linarith [hx.1] : 0 < 1 + x).ne', (by linarith [hx.2] : 0 < 1 - x).ne'⟩
  have primitive (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) r) :
      HasDerivAt (fun t : ℝ => log (1 + t) - log (1 - t)) (2 / (1 - x ^ 2)) x := by
    obtain ⟨plus, minus⟩ := denoms x hx
    have add : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    have derivative := ((hasDerivAt_log plus).comp x add).sub ((hasDerivAt_log minus).comp x sub)
    convert derivative using 1
    · rfl
    · rw [show (1 - x ^ 2) = (1 + x) * (1 - x) by ring]
      field_simp [plus, minus]
      ring
  have continuous : ContinuousOn (fun x : ℝ => 2 / (1 - x ^ 2)) (uIcc 0 r) := by
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    rw [show (1 - x ^ 2) = (1 + x) * (1 - x) by ring]
    exact mul_ne_zero (denoms x hx).1 (denoms x hx).2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt primitive continuous.intervalIntegrable]
  simp

theorem disk_radial_length_diverges :
    Tendsto (fun r : ℝ => ∫ x in (0 : ℝ)..r, 2 / (1 - x ^ 2)) (𝓝[<] 1) atTop := by
  have positiveNear : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have below : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  have approaches : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
    · have tendingToOne : Tendsto (fun r : ℝ => r) (𝓝[<] (1 : ℝ)) (𝓝 1) := nhdsWithin_le_nhds
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendingToOne
    · exact below.mono fun r hr => sub_pos.mpr hr
  have logDiverges := tendsto_log_nhdsGT_zero.comp approaches
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [positiveNear, below, tendsto_atBot.mp logDiverges (-M)] with r hr hrOne logBound
  rw [disk_radial_length hr.le hrOne]
  have logNonneg : 0 ≤ log (1 + r) := log_nonneg (by linarith)
  change log (1 - r) ≤ -M at logBound
  linarith

noncomputable def moveToDiskOrigin (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

private theorem disk_denominator_identity (a z : ℂ) :
    Complex.normSq (1 - conj a * z) - Complex.normSq (z - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

private theorem disk_denominator_positive {a z : ℂ} (ha : Complex.normSq a < 1) (hz : Complex.normSq z < 1) :
    0 < Complex.normSq (1 - conj a * z) := by
  linarith [disk_denominator_identity a z, Complex.normSq_nonneg (z - a), mul_pos (sub_pos.mpr ha) (sub_pos.mpr hz)]

private theorem disk_denominator_ne_zero {a z : ℂ} (ha : Complex.normSq a < 1) (hz : Complex.normSq z < 1) :
    1 - conj a * z ≠ 0 := by
  intro eq
  have nonzero := disk_denominator_positive ha hz
  simp [eq] at nonzero

theorem moveToDiskOrigin_sends_center_to_zero (a : ℂ) : moveToDiskOrigin a a = 0 := by simp [moveToDiskOrigin]

theorem moveToDiskOrigin_defect {a z : ℂ} (ha : Complex.normSq a < 1) (hz : Complex.normSq z < 1) :
    1 - Complex.normSq (moveToDiskOrigin a z) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) / Complex.normSq (1 - conj a * z) := by
  rw [moveToDiskOrigin, Complex.normSq_div]
  apply (eq_div_iff (disk_denominator_positive ha hz).ne').mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (disk_denominator_positive ha hz).ne']
  exact disk_denominator_identity a z

theorem moveToDiskOrigin_maps_disk_into_disk {a z : ℂ} (ha : Complex.normSq a < 1) (hz : Complex.normSq z < 1) :
    Complex.normSq (moveToDiskOrigin a z) < 1 := by
  apply sub_pos.mp
  rw [moveToDiskOrigin_defect ha hz]
  exact div_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hz)) (disk_denominator_positive ha hz)

theorem moveToDiskOrigin_hasDerivAt {a z : ℂ} (ha : Complex.normSq a < 1) (hz : Complex.normSq z < 1) :
    HasDerivAt (moveToDiskOrigin a) ((1 - (Complex.normSq a : ℂ)) / (1 - conj a * z) ^ 2) z := by
  have numerator : HasDerivAt (fun t : ℂ => t - a) 1 z := (hasDerivAt_id z).sub_const a
  have denominator : HasDerivAt (fun t : ℂ => 1 - conj a * t) (-conj a) z := by
    simpa using ((hasDerivAt_id z).const_mul (conj a)).const_sub 1
  have derivativeNumerator : 1 - (Complex.normSq a : ℂ) = 1 * (1 - conj a * z) - (z - a) * (-conj a) := by
    rw [← Complex.mul_conj]
    ring
  rw [derivativeNumerator]
  exact numerator.div denominator (disk_denominator_ne_zero ha hz)

theorem moveToDiskOrigin_preserves_length_element {a z : ℂ} (ha : Complex.normSq a < 1) (hz : Complex.normSq z < 1)
    (v : ℂ) : 2 * ‖deriv (moveToDiskOrigin a) z * v‖ / (1 - Complex.normSq (moveToDiskOrigin a z)) =
      2 * ‖v‖ / (1 - Complex.normSq z) := by
  have normNumerator : ‖1 - (Complex.normSq a : ℂ)‖ = 1 - Complex.normSq a := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr ha).le]
  rw [moveToDiskOrigin_defect ha hz, (moveToDiskOrigin_hasDerivAt ha hz).deriv, norm_mul, norm_div, norm_pow,
    normNumerator, ← Complex.normSq_eq_norm_sq]
  field_simp [(disk_denominator_positive ha hz).ne', (sub_pos.mpr ha).ne', (sub_pos.mpr hz).ne']

end MathTraverse.NonEuclideanGeometry
