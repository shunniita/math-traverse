module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace MathTraverse.DescriptiveStatistics

open scoped BigOperators

noncomputable def mean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

noncomputable def centeredSquareSum {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, (x i - mean x) ^ 2

noncomputable def centeredProductSum {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (x i - mean x) * (y i - mean y)

private theorem sum_centered_zero {n : ℕ} (nonempty : 0 < n) (x : Fin n → ℝ) :
    (∑ i, (x i - mean x)) = 0 := by
  have castNonzero : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr nonempty.ne'
  simp only [mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [castNonzero]
  ring

theorem mean_squared_error_decomposition {n : ℕ} (nonempty : 0 < n) (x : Fin n → ℝ) (a : ℝ) :
    (∑ i, (x i - a) ^ 2) = centeredSquareSum x + (n : ℝ) * (mean x - a) ^ 2 := by
  calc
    _ = ∑ i, ((x i - mean x) ^ 2 + (mean x - a) ^ 2 + (2 * (mean x - a)) * (x i - mean x)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_centered_zero nonempty x, mul_zero, add_zero,
        centeredSquareSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem mean_uniquely_minimizes_squared_error {n : ℕ} (nonempty : 0 < n) (x : Fin n → ℝ) (a : ℝ) :
    centeredSquareSum x ≤ (∑ i, (x i - a) ^ 2) ∧
      ((∑ i, (x i - a) ^ 2) = centeredSquareSum x ↔ a = mean x) := by
  have positive : (0 : ℝ) < n := Nat.cast_pos.mpr nonempty
  rw [mean_squared_error_decomposition nonempty]
  refine ⟨le_add_of_nonneg_right (mul_nonneg positive.le (sq_nonneg _)), ?_⟩
  constructor
  · intro equal
    have product : (n : ℝ) * (mean x - a) ^ 2 = 0 := by linarith only [equal]
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp product).resolve_left positive.ne'))).symm
  · rintro rfl
    simp

noncomputable def regressionSlope {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  centeredProductSum x y / centeredSquareSum x

noncomputable def squaredRegressionError {n : ℕ} (x y : Fin n → ℝ) (a b : ℝ) : ℝ :=
  ∑ i, (y i - a * x i - b) ^ 2

theorem regression_error_decomposition {n : ℕ} (nonempty : 0 < n) (x y : Fin n → ℝ)
    (nonconstant : 0 < centeredSquareSum x) (a b : ℝ) :
    squaredRegressionError x y a b =
      squaredRegressionError x y (regressionSlope x y) (mean y - regressionSlope x y * mean x) +
        (a - regressionSlope x y) ^ 2 * centeredSquareSum x + (n : ℝ) * (a * mean x + b - mean y) ^ 2 := by
  let slope := regressionSlope x y
  let dx (i : Fin n) := x i - mean x
  let residual (i : Fin n) := y i - mean y - slope * dx i
  let δ := a - slope
  let shift := a * mean x + b - mean y
  have centered : (∑ i, dx i) = 0 := sum_centered_zero nonempty x
  have residualSum : (∑ i, residual i) = 0 := by
    unfold residual
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_centered_zero nonempty y, centered, mul_zero, sub_zero]
  have orthogonal : (∑ i, residual i * dx i) = 0 := calc
    _ = ∑ i, (dx i * (y i - mean y) - slope * dx i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold residual
      ring
    _ = centeredProductSum x y - slope * centeredSquareSum x := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    _ = 0 := by unfold slope regressionSlope; rw [div_mul_cancel₀ _ nonconstant.ne', sub_self]
  have bestLoss : (∑ i, residual i ^ 2) = squaredRegressionError x y slope (mean y - slope * mean x) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold residual dx
    ring
  calc
    _ = ∑ i, (residual i ^ 2 + δ ^ 2 * dx i ^ 2 + shift ^ 2 -
        (2 * δ) * (residual i * dx i) - (2 * shift) * residual i + (2 * δ * shift) * dx i) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold residual δ shift dx
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, orthogonal, residualSum,
        centered, mul_zero, sub_zero, add_zero, bestLoss, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rfl

theorem regression_uniquely_minimizes_squared_error {n : ℕ} (nonempty : 0 < n) (x y : Fin n → ℝ)
    (nonconstant : 0 < centeredSquareSum x) (a b : ℝ) :
    let slope := regressionSlope x y
    let intercept := mean y - slope * mean x
    squaredRegressionError x y slope intercept ≤ squaredRegressionError x y a b ∧
      (squaredRegressionError x y a b = squaredRegressionError x y slope intercept ↔ a = slope ∧ b = intercept) := by
  dsimp only
  rw [regression_error_decomposition nonempty x y nonconstant a b]
  have nPositive : (0 : ℝ) < n := Nat.cast_pos.mpr nonempty
  have slopeError : 0 ≤ (a - regressionSlope x y) ^ 2 * centeredSquareSum x :=
    mul_nonneg (sq_nonneg _) nonconstant.le
  have interceptError : 0 ≤ (n : ℝ) * (a * mean x + b - mean y) ^ 2 :=
    mul_nonneg nPositive.le (sq_nonneg _)
  refine ⟨by linarith only [slopeError, interceptError], ?_⟩
  constructor
  · intro equal
    have first : (a - regressionSlope x y) ^ 2 * centeredSquareSum x = 0 := by
      linarith only [equal, slopeError, interceptError]
    have last : (n : ℝ) * (a * mean x + b - mean y) ^ 2 = 0 := by
      linarith only [equal, slopeError, interceptError]
    have slope := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp first).resolve_right nonconstant.ne'))
    have centered := sq_eq_zero_iff.mp ((mul_eq_zero.mp last).resolve_left nPositive.ne')
    exact ⟨slope, by rw [← slope]; linarith only [centered]⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem regression_slope_from_correlation {n : ℕ} (nonempty : 0 < n) (x y : Fin n → ℝ)
    (xPositive : 0 < centeredSquareSum x) (yPositive : 0 < centeredSquareSum y) :
    regressionSlope x y = (centeredProductSum x y /
      (Real.sqrt (centeredSquareSum x) * Real.sqrt (centeredSquareSum y))) *
      (Real.sqrt (centeredSquareSum y / n) / Real.sqrt (centeredSquareSum x / n)) := by
  have nPositive : (0 : ℝ) < n := Nat.cast_pos.mpr nonempty
  have scale : Real.sqrt (centeredSquareSum y / n) / Real.sqrt (centeredSquareSum x / n) =
      Real.sqrt (centeredSquareSum y) / Real.sqrt (centeredSquareSum x) := by
    rw [Real.sqrt_div yPositive.le, Real.sqrt_div xPositive.le]
    exact div_div_div_cancel_right₀ (Real.sqrt_pos.mpr nPositive).ne' _ _
  rw [scale]
  symm
  calc
    _ = centeredProductSum x y / Real.sqrt (centeredSquareSum x) ^ 2 := by
      field_simp [(Real.sqrt_pos.mpr xPositive).ne', (Real.sqrt_pos.mpr yPositive).ne']
    _ = _ := by rw [Real.sq_sqrt xPositive.le, regressionSlope]

end MathTraverse.DescriptiveStatistics
