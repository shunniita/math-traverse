module

public import IntegrationTechniques
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section
namespace MathTraverse.FourierSeries

open MeasureTheory Real Set
open scoped Interval

theorem sine_mode_integral (n : ℤ) : (∫ x in -π..π, sin (n * x)) = 0 := by
  apply IntegrationTechniques.integral_symmetry_odd _ (by fun_prop)
  intro x
  simp only [mul_neg, sin_neg]

private theorem cosine_mode_integrable (n : ℤ) :
    IntervalIntegrable (fun x : ℝ => cos (n * x)) volume (-π) π :=
  Continuous.intervalIntegrable (by fun_prop) _ _

theorem cosine_mode_integral (n : ℤ) : (∫ x in -π..π, cos (n * x)) = if n = 0 then 2 * π else 0 := by
  rcases eq_or_ne n 0 with rfl | nonzero
  · simp [sub_neg_eq_add, two_mul]
  · have castNonzero : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr nonzero
    have antiderivative (x : ℝ) : HasDerivAt (fun t : ℝ => sin (n * t) / n) (cos (n * x)) x := by
      have linear : HasDerivAt (fun t : ℝ => n * t) (n : ℝ) x := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (n : ℝ)
      simpa only [Function.comp_def, mul_div_cancel_right₀ _ castNonzero] using
        ((TrigDerivatives.sine_hasDerivAt (n * x)).comp x linear).div_const (n : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => antiderivative x)
      (cosine_mode_integrable n), ite_eq_right nonzero]
    simp [mul_neg, sin_int_mul_pi]

theorem cosine_modes_inner (m n : ℤ) :
    (∫ x in -π..π, cos (m * x) * cos (n * x)) =
      ((if m - n = 0 then 2 * π else 0) + (if m + n = 0 then 2 * π else 0)) / 2 := by
  have product (x : ℝ) : cos (m * x) * cos (n * x) =
      (1 / 2) * (cos ((m - n : ℤ) * x) + cos ((m + n : ℤ) * x)) := by
    rw [Int.cast_sub, Int.cast_add, sub_mul, add_mul, cos_sub, cos_add]
    ring
  simp_rw [product]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (cosine_mode_integrable (m - n)) (cosine_mode_integrable (m + n)),
    cosine_mode_integral, cosine_mode_integral]
  ring

theorem sine_modes_inner (m n : ℤ) :
    (∫ x in -π..π, sin (m * x) * sin (n * x)) =
      ((if m - n = 0 then 2 * π else 0) - (if m + n = 0 then 2 * π else 0)) / 2 := by
  have product (x : ℝ) : sin (m * x) * sin (n * x) =
      (1 / 2) * (cos ((m - n : ℤ) * x) - cos ((m + n : ℤ) * x)) := by
    rw [Int.cast_sub, Int.cast_add, sub_mul, add_mul, cos_sub, cos_add]
    ring
  simp_rw [product]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (cosine_mode_integrable (m - n)) (cosine_mode_integrable (m + n)),
    cosine_mode_integral, cosine_mode_integral]
  ring

theorem sine_cosine_modes_orthogonal (m n : ℤ) :
    (∫ x in -π..π, sin (m * x) * cos (n * x)) = 0 := by
  apply IntegrationTechniques.integral_symmetry_odd _ (by fun_prop)
  intro x
  simp only [mul_neg, sin_neg, cos_neg, neg_mul]

theorem fourier_series_L2 {T : ℝ} [Fact (0 < T)] (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) :
    HasSum (fun n : ℤ => AddCircle.fourierCoeff f n • AddCircle.fourierLp 2 n) f :=
  AddCircle.hasSum_fourier_series_L2 f

theorem parseval_on_interval {a b : ℝ} {f : ℝ → ℂ} (ordered : a < b)
    (squareIntegrable : MemLp f 2 (volume.restrict (Ioc a b))) :
    HasSum (fun n : ℤ => ‖AddCircle.fourierCoeffOn ordered f n‖ ^ 2) ((∫ x in a..b, ‖f x‖ ^ 2) / (b - a)) := by
  simpa only [smul_eq_mul, div_eq_inv_mul] using AddCircle.hasSum_sq_fourierCoeffOn ordered squareIntegrable

private theorem sawtooth_coefficient_sq (n : ℤ) :
    ‖bernoulliFourierCoeff 1 n‖ ^ 2 = 1 / (2 * π * (n : ℝ)) ^ 2 := by
  rw [bernoulliFourierCoeff_eq one_ne_zero]
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, norm_div, norm_neg, norm_one, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos, Complex.norm_I, mul_one,
    Complex.norm_intCast, div_pow, one_pow, mul_pow, sq_abs]

theorem basel_from_sawtooth_parseval :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (π ^ 2 / 6) := by
  let f : ℝ → ℂ := fun x => bernoulliFun 1 x
  have continuous : Continuous f := Complex.continuous_ofReal.comp (continuous_bernoulliFun 1)
  have squareIntegrable : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine MemLp.of_bound continuous.aestronglyMeasurable (1 / 2) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    have lower : 0 < x := hx.1
    have upper : x ≤ 1 := hx.2
    rw [show f x = (bernoulliFun 1 x : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      bernoulliFun_one, abs_le]
    constructor <;> linarith
  have energy : (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) = 1 / 12 := by
    simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs, bernoulliFun_one]
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 2), integral_pow]
    norm_num
  have coefficients : HasSum (fun n : ℤ => 1 / (2 * π * (n : ℝ)) ^ 2) (1 / 12) := by
    have parseval := parseval_on_interval zero_lt_one squareIntegrable
    change HasSum (fun n : ℤ => ‖bernoulliFourierCoeff 1 n‖ ^ 2)
      ((∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) / (1 - 0)) at parseval
    simp only [sawtooth_coefficient_sq, energy, sub_zero, div_one] at parseval
    exact parseval
  have paired : HasSum (fun n : ℕ => 2 / (2 * π * (n : ℝ)) ^ 2) (1 / 12) := by
    simpa only [Int.cast_natCast, Int.cast_neg, Int.cast_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
      div_zero, add_zero, mul_neg, neg_sq, ← two_mul, ← mul_div_assoc, mul_one] using
      coefficients.nat_add_neg
  convert paired.mul_left (2 * π ^ 2) using 1
  · ext n
    rcases eq_or_ne n 0 with rfl | nonzero
    · norm_num
    · have castNonzero : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr nonzero
      field_simp [pi_ne_zero, castNonzero]
  · ring

end MathTraverse.FourierSeries
