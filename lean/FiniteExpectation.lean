module

public import FiniteProbability
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace MathTraverse.FiniteProbability

open Finset

variable {Ω : Type*} [Fintype Ω]

noncomputable def Distribution.expect (p : Distribution Ω) (X : Ω → ℝ) : ℝ := ∑ i, p.weight i * X i

theorem expect_nonnegative (p : Distribution Ω) {X : Ω → ℝ} (nonnegative : ∀ i, 0 ≤ X i) :
    0 ≤ p.expect X := sum_nonneg fun i _ => mul_nonneg (p.nonnegative i) (nonnegative i)

theorem expect_const (p : Distribution Ω) (b : ℝ) : p.expect (fun _ => b) = b := by
  rw [Distribution.expect, ← sum_mul, p.normalized, one_mul]

theorem expect_add (p : Distribution Ω) (X Y : Ω → ℝ) :
    p.expect (fun i => X i + Y i) = p.expect X + p.expect Y := by
  simp only [Distribution.expect, mul_add, sum_add_distrib]

theorem expect_sub (p : Distribution Ω) (X Y : Ω → ℝ) :
    p.expect (fun i => X i - Y i) = p.expect X - p.expect Y := by
  simp only [Distribution.expect, mul_sub, sum_sub_distrib]

theorem expect_scale (p : Distribution Ω) (a : ℝ) (X : Ω → ℝ) :
    p.expect (fun i => a * X i) = a * p.expect X := by
  simp only [Distribution.expect, mul_left_comm _ a, ← mul_sum]

theorem expect_linear (p : Distribution Ω) (a b : ℝ) (X Y : Ω → ℝ) :
    p.expect (fun i => a * X i + b * Y i) = a * p.expect X + b * p.expect Y := by
  rw [expect_add, expect_scale, expect_scale]

noncomputable def productDistribution {Ω' : Type*} [Fintype Ω']
    (p : Distribution Ω) (q : Distribution Ω') : Distribution (Ω × Ω') where
  weight i := p.weight i.1 * q.weight i.2
  nonnegative i := mul_nonneg (p.nonnegative i.1) (q.nonnegative i.2)
  normalized := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, q.normalized, mul_one, p.normalized]

theorem expect_independent_product {Ω' : Type*} [Fintype Ω'] (p : Distribution Ω) (q : Distribution Ω')
    (X : Ω → ℝ) (Y : Ω' → ℝ) :
    (productDistribution p q).expect (fun i => X i.1 * Y i.2) = p.expect X * q.expect Y := by
  unfold Distribution.expect productDistribution
  rw [Fintype.sum_prod_type]
  simp only [mul_mul_mul_comm (p.weight _) (q.weight _), ← mul_sum, ← sum_mul]

noncomputable def Distribution.variance (p : Distribution Ω) (X : Ω → ℝ) : ℝ :=
  p.expect (fun i => (X i - p.expect X) ^ 2)

noncomputable def Distribution.stdDev (p : Distribution Ω) (X : Ω → ℝ) : ℝ := Real.sqrt (p.variance X)

theorem variance_nonnegative (p : Distribution Ω) (X : Ω → ℝ) : 0 ≤ p.variance X :=
  expect_nonnegative p fun _ => sq_nonneg _

theorem variance_eq_second_moment (p : Distribution Ω) (X : Ω → ℝ) :
    p.variance X = p.expect (fun i => X i ^ 2) - p.expect X ^ 2 := by
  have equal (i : Ω) : (X i - p.expect X) ^ 2 = (X i ^ 2 - (2 * p.expect X) * X i) + p.expect X ^ 2 := by ring
  unfold Distribution.variance
  simp_rw [equal]
  rw [expect_add, expect_sub, expect_scale, expect_const]
  ring

theorem variance_affine (p : Distribution Ω) (a b : ℝ) (X : Ω → ℝ) :
    p.variance (fun i => a * X i + b) = a ^ 2 * p.variance X := by
  unfold Distribution.variance
  rw [expect_add, expect_scale, expect_const]
  have equal (i : Ω) : (a * X i + b - (a * p.expect X + b)) ^ 2 = a ^ 2 * (X i - p.expect X) ^ 2 := by ring
  simp_rw [equal]
  rw [expect_scale]

noncomputable def Distribution.cov (p : Distribution Ω) (X Y : Ω → ℝ) : ℝ :=
  p.expect (fun i => (X i - p.expect X) * (Y i - p.expect Y))

theorem covariance_eq_product_moment (p : Distribution Ω) (X Y : Ω → ℝ) :
    p.cov X Y = p.expect (fun i => X i * Y i) - p.expect X * p.expect Y := by
  have equal (i : Ω) : (X i - p.expect X) * (Y i - p.expect Y) =
      (X i * Y i - (p.expect Y * X i + p.expect X * Y i)) + p.expect X * p.expect Y := by ring
  unfold Distribution.cov
  simp_rw [equal]
  rw [expect_add, expect_sub, expect_add, expect_scale, expect_scale, expect_const]
  ring

theorem variance_add (p : Distribution Ω) (X Y : Ω → ℝ) :
    p.variance (fun i => X i + Y i) = p.variance X + p.variance Y + 2 * p.cov X Y := by
  unfold Distribution.variance Distribution.cov
  rw [expect_add p X Y]
  have equal (i : Ω) : (X i + Y i - (p.expect X + p.expect Y)) ^ 2 =
      ((X i - p.expect X) ^ 2 + (Y i - p.expect Y) ^ 2) + 2 * ((X i - p.expect X) * (Y i - p.expect Y)) := by ring
  simp_rw [equal]
  rw [expect_add, expect_add, expect_scale]

theorem chebyshev_at_positive_threshold [DecidableEq Ω] (p : Distribution Ω) (X : Ω → ℝ) {t : ℝ}
    (positive : 0 < t) [DecidablePred fun i => t ≤ |X i - p.expect X|] :
    p.prob (univ.filter fun i => t ≤ |X i - p.expect X|) ≤ p.variance X / t ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos positive)).mpr
  change (∑ i ∈ univ.filter (fun i => t ≤ |X i - p.expect X|), p.weight i) * t ^ 2 ≤
    ∑ i, p.weight i * (X i - p.expect X) ^ 2
  rw [sum_mul, sum_filter]
  apply sum_le_sum
  intro i _
  by_cases large : t ≤ |X i - p.expect X|
  · rw [ite_eq_left large]
    apply mul_le_mul_of_nonneg_left _ (p.nonnegative i)
    exact sq_le_sq.mpr (by simpa only [abs_of_pos positive] using large)
  · rw [ite_eq_right large]
    exact mul_nonneg (p.nonnegative i) (sq_nonneg _)

theorem chebyshev [DecidableEq Ω] (p : Distribution Ω) (X : Ω → ℝ) {k : ℝ}
    (positiveK : 0 < k) (positiveVariance : 0 < p.variance X)
    [DecidablePred fun i => k * p.stdDev X ≤ |X i - p.expect X|] :
    p.prob (univ.filter fun i => k * p.stdDev X ≤ |X i - p.expect X|) ≤ 1 / k ^ 2 := by
  have positiveDev : 0 < p.stdDev X := Real.sqrt_pos.mpr positiveVariance
  have bound := chebyshev_at_positive_threshold p X (mul_pos positiveK positiveDev)
  have square : (p.stdDev X) ^ 2 = p.variance X := Real.sq_sqrt positiveVariance.le
  rw [mul_pow, square, mul_comm (k ^ 2), ← div_div, div_self positiveVariance.ne'] at bound
  exact bound

private theorem expect_congr_on_support (p : Distribution Ω) {X Y : Ω → ℝ}
    (same : ∀ i, 0 < p.weight i → X i = Y i) : p.expect X = p.expect Y := by
  unfold Distribution.expect
  apply sum_congr rfl
  intro i _
  rcases (p.nonnegative i).eq_or_lt with zero | positive
  · rw [← zero, zero_mul, zero_mul]
  · rw [same i positive]

private theorem variance_congr_on_support (p : Distribution Ω) {X Y : Ω → ℝ}
    (same : ∀ i, 0 < p.weight i → X i = Y i) : p.variance X = p.variance Y := by
  unfold Distribution.variance
  rw [expect_congr_on_support p same]
  exact expect_congr_on_support p fun i hi => by rw [same i hi]

private theorem covariance_congr_right (p : Distribution Ω) (X : Ω → ℝ) {Y Z : Ω → ℝ}
    (same : ∀ i, 0 < p.weight i → Y i = Z i) : p.cov X Y = p.cov X Z := by
  unfold Distribution.cov
  rw [expect_congr_on_support p same]
  exact expect_congr_on_support p fun i hi => by rw [same i hi]

private theorem covariance_affine_right (p : Distribution Ω) (X Y : Ω → ℝ) (a b : ℝ) :
    p.cov X (fun i => a * Y i + b) = a * p.cov X Y := by
  unfold Distribution.cov
  rw [expect_add, expect_scale, expect_const]
  have equal (i : Ω) : (X i - p.expect X) * (a * Y i + b - (a * p.expect Y + b)) =
      a * ((X i - p.expect X) * (Y i - p.expect Y)) := by ring
  simp_rw [equal, expect_scale]

private theorem variance_zero_on_support (p : Distribution Ω) (X : Ω → ℝ) (zero : p.variance X = 0) :
    ∀ i, 0 < p.weight i → X i = p.expect X := by
  have each : ∀ i : Ω, 0 ≤ p.weight i * (X i - p.expect X) ^ 2 :=
    fun i => mul_nonneg (p.nonnegative i) (sq_nonneg _)
  change (∑ i, p.weight i * (X i - p.expect X) ^ 2) = 0 at zero
  intro i positive
  have term := (sum_eq_zero_iff_of_nonneg (fun j _ => each j)).mp zero i (mem_univ i)
  have square := (mul_eq_zero.mp term).resolve_left positive.ne'
  apply sub_eq_zero.mp
  by_contra nonzero
  exact pow_ne_zero 2 nonzero square

private theorem variance_sub_scaled (p : Distribution Ω) (X Y : Ω → ℝ) (a : ℝ) :
    p.variance (fun i => Y i - a * X i) = p.variance Y - 2 * a * p.cov X Y + a ^ 2 * p.variance X := by
  have expanded (i : Ω) : (Y i - a * X i) ^ 2 =
      (Y i ^ 2 - (2 * a) * (X i * Y i)) + a ^ 2 * X i ^ 2 := by ring
  rw [variance_eq_second_moment p (fun i => Y i - a * X i), expect_sub, expect_scale]
  simp_rw [expanded]
  rw [expect_add, expect_sub, expect_scale, expect_scale, covariance_eq_product_moment,
    variance_eq_second_moment p Y, variance_eq_second_moment p X]
  ring

private theorem residual_variance_identity (p : Distribution Ω) (X Y : Ω → ℝ) (positiveX : 0 < p.variance X) :
    p.variance X * p.variance (fun i => Y i - (p.cov X Y / p.variance X) * X i) =
      p.variance X * p.variance Y - p.cov X Y ^ 2 := by
  rw [variance_sub_scaled]
  field_simp [positiveX.ne']
  ring

noncomputable def Distribution.correlation (p : Distribution Ω) (X Y : Ω → ℝ) : ℝ :=
  p.cov X Y / (p.stdDev X * p.stdDev Y)

private theorem stdDev_product_sq (p : Distribution Ω) (X Y : Ω → ℝ) :
    (p.stdDev X * p.stdDev Y) ^ 2 = p.variance X * p.variance Y := by
  rw [mul_pow, Distribution.stdDev, Distribution.stdDev, Real.sq_sqrt (variance_nonnegative p X),
    Real.sq_sqrt (variance_nonnegative p Y)]

theorem correlation_abs_le_one (p : Distribution Ω) (X Y : Ω → ℝ)
    (positiveX : 0 < p.variance X) (positiveY : 0 < p.variance Y) : |p.correlation X Y| ≤ 1 := by
  have stdPositive : 0 < p.stdDev X * p.stdDev Y := mul_pos (Real.sqrt_pos.mpr positiveX) (Real.sqrt_pos.mpr positiveY)
  have square : p.cov X Y ^ 2 ≤ p.variance X * p.variance Y := by
    apply sub_nonneg.mp
    rw [← residual_variance_identity p X Y positiveX]
    exact mul_nonneg positiveX.le (variance_nonnegative p _)
  rw [← stdDev_product_sq] at square
  rw [Distribution.correlation, abs_div, abs_of_pos stdPositive, div_le_one₀ stdPositive]
  simpa only [abs_of_pos stdPositive] using sq_le_sq.mp square

private theorem correlation_abs_eq_one_iff_sq (p : Distribution Ω) (X Y : Ω → ℝ)
    (positiveX : 0 < p.variance X) (positiveY : 0 < p.variance Y) :
    |p.correlation X Y| = 1 ↔ p.cov X Y ^ 2 = p.variance X * p.variance Y := by
  have stdPositive : 0 < p.stdDev X * p.stdDev Y := mul_pos (Real.sqrt_pos.mpr positiveX) (Real.sqrt_pos.mpr positiveY)
  rw [Distribution.correlation, abs_div, abs_of_pos stdPositive, div_eq_iff stdPositive.ne', one_mul, ← stdDev_product_sq]
  constructor
  · intro equal
    rw [← equal, sq_abs]
  · intro equal
    have h := congrArg Real.sqrt equal
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_pos stdPositive] at h
    exact h

theorem correlation_abs_eq_one_iff (p : Distribution Ω) (X Y : Ω → ℝ)
    (positiveX : 0 < p.variance X) (positiveY : 0 < p.variance Y) :
    |p.correlation X Y| = 1 ↔ ∃ a b : ℝ, ∀ i, 0 < p.weight i → Y i = a * X i + b := by
  rw [correlation_abs_eq_one_iff_sq p X Y positiveX positiveY]
  constructor
  · intro equal
    let a := p.cov X Y / p.variance X
    let residual (i : Ω) := Y i - a * X i
    have h := residual_variance_identity p X Y positiveX
    rw [equal, sub_self] at h
    have zero : p.variance residual = 0 := (mul_eq_zero.mp h).resolve_left positiveX.ne'
    refine ⟨a, p.expect residual, fun i hi => ?_⟩
    have value := variance_zero_on_support p residual zero i hi
    change Y i - a * X i = p.expect residual at value
    linarith only [value]
  · rintro ⟨a, b, relation⟩
    have var : p.variance Y = a ^ 2 * p.variance X :=
      (variance_congr_on_support p relation).trans (variance_affine p a b X)
    have cov : p.cov X Y = a * p.variance X := by
      rw [covariance_congr_right p X relation, covariance_affine_right]
      simp only [Distribution.cov, Distribution.variance, pow_two]
    rw [cov, var]
    ring

end MathTraverse.FiniteProbability
