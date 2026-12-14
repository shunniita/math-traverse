module

public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section
namespace MathTraverse.ComplexAnalysis

open Complex Metric Set
open scoped ComplexConjugate

theorem cauchy_riemann_components {f : ℂ → ℂ} {z : ℂ} {D : ℂ →L[ℝ] ℂ}
    (realDerivative : HasFDerivAt f D z) :
    DifferentiableAt ℂ f z ↔ (D 1).re = (D I).im ∧ (D I).re = -(D 1).im := by
  rw [differentiableAt_complex_iff_differentiableAt_real, realDerivative.fderiv,
    and_iff_right realDerivative.differentiableAt, smul_eq_mul, Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂.symm, h₁⟩, fun ⟨h₁, h₂⟩ => ⟨h₂, h₁.symm⟩⟩

theorem conjugation_nowhere_complex_differentiable (z : ℂ) :
    ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) z := by
  have derivative : HasFDerivAt (conj : ℂ → ℂ) (conjCLE : ℂ →L[ℝ] ℂ) z :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  rw [cauchy_riemann_components derivative]
  norm_num [conjCLE_apply, conj_re, conj_im]

theorem cauchy_circle_zero {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (radius : 0 ≤ R)
    (holomorphic : DiffContOnCl ℂ f (ball c R)) : (∮ z in C(c, R), f z) = 0 :=
  holomorphic.circleIntegral_eq_zero radius

theorem cauchy_circle_formula {f : ℂ → ℂ} {c a : ℂ} {R : ℝ}
    (holomorphic : DiffContOnCl ℂ f (ball c R)) (inside : a ∈ ball c R) :
    f a = (2 * ↑Real.pi * I)⁻¹ * (∮ z in C(c, R), f z / (z - a)) := by
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm (f _) _] using
    (holomorphic.two_pi_i_inv_smul_circleIntegral_sub_inv_smul inside).symm

theorem holomorphic_is_analytic {U : Set ℂ} {f : ℂ → ℂ} (domain : IsOpen U)
    (holomorphic : DifferentiableOn ℂ f U) {a : ℂ} (inside : a ∈ U) : AnalyticAt ℂ f a :=
  holomorphic.analyticAt (domain.mem_nhds inside)

theorem liouville {f : ℂ → ℂ} (entire : Differentiable ℂ f) (bounded : Bornology.IsBounded (range f)) :
    ∀ z, f z = f 0 := fun z => entire.apply_eq_apply_of_bounded bounded z 0

theorem circle_integral_laurent_monomial {c a : ℂ} {R : ℝ} (inside : a ∈ ball c R) (n : ℤ) :
    (∮ z in C(c, R), (z - a) ^ n) = if n = -1 then 2 * ↑Real.pi * I else 0 := by
  rcases eq_or_ne n (-1) with rfl | nonzero
  · simpa using circleIntegral.integral_sub_inv_of_mem_ball inside
  · rw [ite_eq_right nonzero, circleIntegral.integral_sub_zpow_of_ne nonzero]

theorem joukowski_on_circle {z : ℂ} (unit : ‖z‖ = 1) : z + z⁻¹ = ((2 * z.re : ℝ) : ℂ) := by
  have sqNorm : normSq z = 1 := by simp [← Complex.sq_norm, unit]
  rw [Complex.inv_def, sqNorm, inv_one, ofReal_one, mul_one]
  apply Complex.ext <;> simp [two_mul]

theorem joukowski_unit_circle_image (w : ℂ) :
    (∃ z : ℂ, ‖z‖ = 1 ∧ z + z⁻¹ = w) ↔ w.im = 0 ∧ w.re ∈ Icc (-2) 2 := by
  constructor
  · rintro ⟨z, unit, rfl⟩
    rw [joukowski_on_circle unit]
    have bounds := abs_le.mp (unit ▸ abs_re_le_norm z)
    refine ⟨ofReal_im _, ?_⟩
    change -2 ≤ 2 * z.re ∧ 2 * z.re ≤ 2
    constructor <;> linarith [bounds.1, bounds.2]
  · intro ⟨imaginary, lower, upper⟩
    let x := w.re / 2
    have inside : 0 ≤ 1 - x ^ 2 := by
      have lo : 0 ≤ 1 + x := by dsimp [x]; linarith
      have hi : 0 ≤ 1 - x := by dsimp [x]; linarith
      nlinarith [mul_nonneg lo hi]
    let z : ℂ := ⟨x, Real.sqrt (1 - x ^ 2)⟩
    have energy : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, normSq_apply]
      change x * x + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1
      rw [← pow_two (Real.sqrt _), Real.sq_sqrt inside]
      ring
    have unit : ‖z‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg z), energy, Real.sqrt_one]
    refine ⟨z, unit, ?_⟩
    rw [joukowski_on_circle unit]
    apply Complex.ext
    · change 2 * (w.re / 2) = w.re
      ring
    · exact imaginary.symm

end MathTraverse.ComplexAnalysis
