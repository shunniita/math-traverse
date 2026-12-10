module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace MathTraverse.ProofExamples

theorem new_prime_factors_example :
    2 * 3 * 5 * 7 * 11 * 13 + 1 = 59 * 509 ∧ Nat.Prime 59 ∧ Nat.Prime 509 := by
  norm_num

theorem euler_polynomial_forty_cases (n : Fin 40) : Nat.Prime (n.val ^ 2 + n.val + 41) := by
  have bound := n.isLt
  interval_cases n.val <;> norm_num

theorem euler_polynomial_counterexample :
    (40 ^ 2 + 40 + 41 : ℕ) = 41 ^ 2 ∧ ¬Nat.Prime (40 ^ 2 + 40 + 41) := by
  norm_num

theorem fermat_number_five_factorization : (2 ^ (2 ^ 5) + 1 : ℕ) = 641 * 6700417 := by
  decide

theorem polynomial_shift_injective_not_surjective :
    Function.Injective (fun p : Polynomial ℝ => Polynomial.X * p) ∧
      ¬Function.Surjective (fun p : Polynomial ℝ => Polynomial.X * p) := by
  refine ⟨fun _ _ h => mul_left_cancel₀ Polynomial.X_ne_zero h, ?_⟩
  intro surjective
  obtain ⟨p, target⟩ := surjective 1
  have atZero := congrArg (Polynomial.eval 0) target
  simp at atZero

theorem real_numbers_not_enumerable (f : ℕ → ℝ) : ¬Function.Surjective f := by
  intro onto
  have countable : (Set.range f).Countable := Set.countable_range f
  rw [Set.range_eq_univ.mpr onto] at countable
  exact Cardinal.not_countable_real countable

end MathTraverse.ProofExamples
