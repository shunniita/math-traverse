module

public import ConicGeometry
public import IntegralCalculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section
namespace MathTraverse.ParametricCurves

open MeasureTheory Set
open MathTraverse.CoordinateGeometry MathTraverse.TrigDerivatives MathTraverse.IntegralCalculus
open scoped Interval

theorem polar_coordinates (x y : ℝ) :
    ∃ (r θ : ℝ), 0 ≤ r ∧ x = r * Real.cos θ ∧ y = r * Real.sin θ ∧ r = Real.sqrt (x ^ 2 + y ^ 2) := by
  let z : ℂ := ⟨x, y⟩
  have radius : ‖z‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (x * x + y * y) = _
    rw [pow_two, pow_two]
  by_cases zero : z = 0
  · have fallbackX : x = 0 := congrArg Complex.re zero
    have fallbackY : y = 0 := congrArg Complex.im zero
    exact ⟨0, 0, le_rfl, by simp [fallbackX], by simp [fallbackY], by simp [fallbackX, fallbackY]⟩
  · have nonzero := norm_ne_zero_iff.mpr zero
    refine ⟨‖z‖, z.arg, norm_nonneg _, ?_, ?_, radius⟩
    · rw [Complex.cos_arg zero, mul_comm, div_mul_cancel₀ _ nonzero]
    · rw [Complex.sin_arg, mul_comm, div_mul_cancel₀ _ nonzero]

theorem polar_two_circle_equations (a r θ : ℝ) (positive : 0 < r) :
    (r * Real.cos θ - a) ^ 2 + (r * Real.sin θ) ^ 2 = a ^ 2 ↔ r = 2 * a * Real.cos θ := by
  have reduction : (r * Real.cos θ - a) ^ 2 + (r * Real.sin θ) ^ 2 - a ^ 2 =
      r * (r - 2 * a * Real.cos θ) := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [← sub_eq_zero, reduction, mul_eq_zero, or_iff_right positive.ne', sub_eq_zero]

theorem polar_conic_equation (r e l θ : ℝ) (nonzero : 1 + e * Real.cos θ ≠ 0) :
    r = l - e * (r * Real.cos θ) ↔ r = l / (1 + e * Real.cos θ) := by
  rw [eq_div_iff nonzero]
  constructor <;> intro equal <;> linear_combination equal

theorem cycloid_derivatives (r t : ℝ) :
    HasDerivAt (fun s => r * (s - Real.sin s)) (r * (1 - Real.cos t)) t ∧
      HasDerivAt (fun s => r * (1 - Real.cos s)) (r * Real.sin t) t := by
  refine ⟨((hasDerivAt_id t).sub (sine_hasDerivAt t)).const_mul r, ?_⟩
  simpa only [neg_neg] using ((cosine_hasDerivAt t).const_sub 1).const_mul r

theorem cycloid_speed {r t : ℝ} (radius : 0 ≤ r) (inside : t ∈ Icc 0 (2 * Real.pi)) :
    Real.sqrt ((r * (1 - Real.cos t)) ^ 2 + (r * Real.sin t) ^ 2) = 2 * r * Real.sin (t / 2) := by
  have sineNonneg : 0 ≤ Real.sin (t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [inside.1]) (by linarith [inside.2])
  have rightNonneg : 0 ≤ 2 * r * Real.sin (t / 2) := mul_nonneg (mul_nonneg (by norm_num) radius) sineNonneg
  have double := Real.cos_two_mul_eq_one_sub (t / 2)
  rw [show 2 * (t / 2) = t by ring] at double
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) rightNonneg).mp
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t - 2 * r ^ 2 * double

theorem cycloid_length_integral {r : ℝ} (radius : 0 ≤ r) :
    (∫ t in 0..(2 * Real.pi), Real.sqrt ((r * (1 - Real.cos t)) ^ 2 + (r * Real.sin t) ^ 2)) = 8 * r := by
  have ordered : 0 ≤ 2 * Real.pi := by positivity
  have integrands (t : ℝ) (inside : t ∈ uIcc 0 (2 * Real.pi)) :
      Real.sqrt ((r * (1 - Real.cos t)) ^ 2 + (r * Real.sin t) ^ 2) = 2 * r * Real.sin (t / 2) :=
    cycloid_speed radius (by rwa [uIcc_of_le ordered] at inside)
  rw [intervalIntegral.integral_congr integrands]
  let primitive (t : ℝ) := (-4 * r) * Real.cos (t / 2)
  have derivative (t : ℝ) : HasDerivAt primitive (2 * r * Real.sin (t / 2)) t := by
    have cosine := (cosine_hasDerivAt (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
    apply (cosine.const_mul (-4 * r)).congr_deriv
    ring
  have continuous : Continuous (fun t : ℝ => 2 * r * Real.sin (t / 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivative t) (continuous.intervalIntegrable _ _)]
  simp only [primitive, zero_div, Real.cos_zero, show (2 * Real.pi) / 2 = Real.pi by ring, Real.cos_pi, mul_one]
  ring

theorem cycloid_area_integral (r : ℝ) :
    (∫ t in 0..(2 * Real.pi), (r * (1 - Real.cos t)) * (r * (1 - Real.cos t))) = 3 * Real.pi * r ^ 2 := by
  let primitive (t : ℝ) := r ^ 2 * (3 / 2 * t - 2 * Real.sin t + Real.sin (2 * t) / 4)
  have derivative (t : ℝ) : HasDerivAt primitive ((r * (1 - Real.cos t)) * (r * (1 - Real.cos t))) t := by
    have line : HasDerivAt (fun z : ℝ => 2 * z) 2 t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul 2
    have first := ((hasDerivAt_id t).const_mul (3 / 2)).sub ((sine_hasDerivAt t).const_mul 2)
    have second := ((sine_hasDerivAt (2 * t)).comp t line).div_const 4
    apply ((first.add second).const_mul (r ^ 2)).congr_deriv
    rw [Real.cos_two_mul]
    ring
  have continuous : Continuous (fun t : ℝ => (r * (1 - Real.cos t)) * (r * (1 - Real.cos t))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivative t) (continuous.intervalIntegrable _ _)]
  have period : Real.sin (2 * (2 * Real.pi)) = 0 := by rw [Real.sin_two_mul, Real.sin_two_pi, mul_zero, zero_mul]
  simp only [primitive, Real.sin_two_pi, period, Real.sin_zero, mul_zero, sub_zero, zero_div, add_zero]
  ring

end MathTraverse.ParametricCurves
