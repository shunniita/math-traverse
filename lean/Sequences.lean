module

public import Mathlib.Analysis.SpecificLimits.Fibonacci
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace MathTraverse.Sequences

open Filter
open scoped BigOperators Topology goldenRatio

theorem arithmetic_sequence {u : ℕ → ℝ} (d : ℝ) (law : ∀ n, u (n + 1) = u n + d) (n : ℕ) :
    u n = u 0 + (n : ℝ) * d := by
  induction n with
  | zero => simp
  | succ n ih => rw [law, ih, Nat.cast_succ]; ring

theorem arithmetic_sequence_sum (a d : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (a + (k : ℝ) * d)) = (n : ℝ) * (2 * a + ((n : ℝ) - 1) * d) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem geometric_sequence {u : ℕ → ℝ} (r : ℝ) (law : ∀ n, u (n + 1) = r * u n) (n : ℕ) :
    u n = u 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [law, ih, pow_succ]; ring

theorem finite_geometric_sum {r : ℝ} (nonunit : r ≠ 1) (a : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, a * r ^ k) = a * (1 - r ^ n) / (1 - r) := by
  apply (eq_div_iff (sub_ne_zero.mpr nonunit.symm)).mpr
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

theorem sum_first_integers (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem sum_first_squares (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2) = (n : ℝ) * ((n : ℝ) + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem sum_first_cubes (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 3) = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem telescope_first_differences (u : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (u (k + 1) - u k)) = u n - u 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem telescope_reciprocals (n : ℕ) :
    (∑ k ∈ Finset.range n, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) = 1 - 1 / ((n : ℝ) + 1) := by
  have step (k : ℕ) : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
    rw [Nat.cast_succ]
    have positive : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have nextPositive : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    field_simp [positive.ne', nextPositive.ne', show (k : ℝ) + 1 + 1 ≠ 0 by positivity]
    ring
  simp_rw [step]
  let v (k : ℕ) : ℝ := -(1 / ((k : ℝ) + 1))
  calc
    _ = ∑ k ∈ Finset.range n, (v (k + 1) - v k) := by
      apply Finset.sum_congr rfl
      intro k _
      unfold v
      ring
    _ = v n - v 0 := telescope_first_differences v n
    _ = _ := by simp only [v, Nat.cast_zero, zero_add, div_one]; ring

theorem affine_recurrence_fixed_point {u : ℕ → ℝ} {p q : ℝ} (nonunit : p ≠ 1)
    (law : ∀ n, u (n + 1) = p * u n + q) (n : ℕ) :
    u n = q / (1 - p) + (u 0 - q / (1 - p)) * p ^ n := by
  let fixed := q / (1 - p)
  have fixedPoint : (1 - p) * fixed = q := by
    rw [mul_comm, div_mul_cancel₀ _ (sub_ne_zero.mpr nonunit.symm)]
  have centered (k : ℕ) : u (k + 1) - fixed = p * (u k - fixed) := by
    rw [law]
    linear_combination -fixedPoint
  have solution := geometric_sequence (u := fun k => u k - fixed) p centered n
  change u n = fixed + (u 0 - fixed) * p ^ n
  linarith only [solution]

private theorem second_order_recurrence_unique {u v : ℕ → ℝ} {p q : ℝ}
    (uLaw : ∀ n, u (n + 2) = p * u (n + 1) + q * u n)
    (vLaw : ∀ n, v (n + 2) = p * v (n + 1) + q * v n)
    (atZero : u 0 = v 0) (atOne : u 1 = v 1) (n : ℕ) : u n = v n := by
  induction n using Nat.twoStepInduction with
  | zero => exact atZero
  | one => exact atOne
  | more n h₀ h₁ => rw [uLaw, vLaw, h₀, h₁]

theorem second_order_distinct_roots {u : ℕ → ℝ} {p q a b : ℝ} (different : a ≠ b)
    (aRoot : a ^ 2 = p * a + q) (bRoot : b ^ 2 = p * b + q)
    (law : ∀ n, u (n + 2) = p * u (n + 1) + q * u n) :
    ∃ A B : ℝ, ∀ n, u n = A * a ^ n + B * b ^ n := by
  let A := (u 1 - b * u 0) / (a - b)
  let B := (a * u 0 - u 1) / (a - b)
  let v (n : ℕ) := A * a ^ n + B * b ^ n
  have vLaw (n : ℕ) : v (n + 2) = p * v (n + 1) + q * v n := by
    simp only [v, pow_add, pow_one, aRoot, bRoot]
    ring
  have denominator := sub_ne_zero.mpr different
  have atZero : u 0 = v 0 := by
    simp only [v, A, B, pow_zero, mul_one]
    field_simp [denominator]
    ring
  have atOne : u 1 = v 1 := by
    simp only [v, A, B, pow_one]
    field_simp [denominator]
    ring
  exact ⟨A, B, second_order_recurrence_unique law vLaw atZero atOne⟩

theorem second_order_repeated_nonzero_root {u : ℕ → ℝ} {a : ℝ} (nonzero : a ≠ 0)
    (law : ∀ n, u (n + 2) = (2 * a) * u (n + 1) - a ^ 2 * u n) :
    ∃ A B : ℝ, ∀ n, u n = (A + B * (n : ℝ)) * a ^ n := by
  let B := u 1 / a - u 0
  let v (n : ℕ) := (u 0 + B * (n : ℝ)) * a ^ n
  have uLaw (n : ℕ) : u (n + 2) = (2 * a) * u (n + 1) + (-(a ^ 2)) * u n := by
    rw [law, neg_mul, sub_eq_add_neg]
  have vLaw (n : ℕ) : v (n + 2) = (2 * a) * v (n + 1) + (-(a ^ 2)) * v n := by
    simp only [v, Nat.cast_add, Nat.cast_ofNat, pow_add, pow_one, Nat.cast_one]
    ring
  have atZero : u 0 = v 0 := by simp [v]
  have atOne : u 1 = v 1 := by
    simp only [v, B, Nat.cast_one, mul_one, pow_one]
    rw [show u 0 + (u 1 / a - u 0) = u 1 / a by ring, div_mul_cancel₀ _ nonzero]
  exact ⟨u 0, B, second_order_recurrence_unique uLaw vLaw atZero atOne⟩

theorem fibonacci_closed_form (n : ℕ) :
    (Nat.fib n : ℝ) = (((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n) / Real.sqrt 5 :=
  Real.coe_fib_eq n

theorem fibonacci_ratio_limit :
    Tendsto (fun n : ℕ => (Nat.fib (n + 1) : ℝ) / Nat.fib n) atTop (𝓝 ((1 + Real.sqrt 5) / 2)) :=
  tendsto_fib_succ_div_fib_atTop

end MathTraverse.Sequences
