module

public import ProbabilityLimitLaws
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Iterate

@[expose] public section
namespace MathTraverse.RandomizedMethods

open Function

theorem finite_iteration_eventually_periodic {S : Type*} [Fintype S] (next : S → S) (start : S) :
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card S ∧ ∀ k : ℕ, next^[i + k] start = next^[j + k] start := by
  let samples (i : Fin (Fintype.card S + 1)) := next^[i.val] start
  have repeated : ¬Injective samples := by
    intro injective
    have bound := Fintype.card_le_of_injective samples injective
    rw [Fintype.card_fin] at bound
    omega
  obtain ⟨i, j, equalState, distinct⟩ := not_injective_iff.mp repeated
  have continues (i j : Fin (Fintype.card S + 1)) (same : samples i = samples j) :
      ∀ k : ℕ, next^[i.val + k] start = next^[j.val + k] start := by
    intro k
    induction k with
    | zero => exact same
    | succ k ih =>
        simpa only [Nat.add_succ, iterate_succ_apply'] using congrArg next ih
  have unequalVal : i.val ≠ j.val := fun h => distinct (Fin.ext h)
  rcases lt_or_gt_of_ne unequalVal with before | after
  · exact ⟨i.val, j.val, before, Nat.le_of_lt_succ j.isLt, continues i j equalState⟩
  · exact ⟨j.val, i.val, after, Nat.le_of_lt_succ i.isLt, continues j i equalState.symm⟩

def linearCongruentialStep {m : ℕ} [NeZero m] (a c : ℕ) (x : Fin m) : Fin m :=
  ⟨(a * x + c) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩

theorem linear_congruential_period {m : ℕ} [NeZero m] (a c : ℕ) (start : Fin m) :
    ∃ i j : ℕ, i < j ∧ j ≤ m ∧
      ∀ k : ℕ, (linearCongruentialStep a c)^[i + k] start = (linearCongruentialStep a c)^[j + k] start := by
  simpa only [Fintype.card_fin] using finite_iteration_eventually_periodic (linearCongruentialStep a c) start

end MathTraverse.RandomizedMethods
