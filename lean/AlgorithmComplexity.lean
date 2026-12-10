module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
namespace MathTraverse.AlgorithmComplexity

open Real

inductive DecisionTree (α : Type*) where
  | leaf (answer : α)
  | compare (left right : DecisionTree α)

def DecisionTree.depth {α : Type*} : DecisionTree α → ℕ
  | .leaf _ => 0
  | .compare left right => max left.depth right.depth + 1

def DecisionTree.answers {α : Type*} [DecidableEq α] : DecisionTree α → Finset α
  | .leaf answer => {answer}
  | .compare left right => left.answers ∪ right.answers

theorem DecisionTree.card_answers_le {α : Type*} [DecidableEq α] (tree : DecisionTree α) :
    tree.answers.card ≤ 2 ^ tree.depth := by
  induction tree with
  | leaf answer => simp [answers, depth]
  | compare left right lh rh =>
      let d := max left.depth right.depth
      have lbound := lh.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left left.depth right.depth))
      have rbound := rh.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right left.depth right.depth))
      calc
        (compare left right).answers.card ≤ left.answers.card + right.answers.card := Finset.card_union_le _ _
        _ ≤ 2 ^ d + 2 ^ d := Nat.add_le_add lbound rbound
        _ = 2 ^ (compare left right).depth := by rw [depth, pow_succ, Nat.mul_two]

theorem comparison_sort_factorial_lower_bound {n : ℕ} (tree : DecisionTree (Equiv.Perm (Fin n)))
    (allOrders : ∀ order, order ∈ tree.answers) : n.factorial ≤ 2 ^ tree.depth := by
  have full : tree.answers = Finset.univ := Finset.eq_univ_of_forall allOrders
  simpa [full, Fintype.card_perm] using tree.card_answers_le

theorem comparison_sort_log_lower_bound {n : ℕ} (tree : DecisionTree (Equiv.Perm (Fin n)))
    (allOrders : ∀ order, order ∈ tree.answers) (large : 4 ≤ n) :
    (n : ℝ) * log n / 4 ≤ (tree.depth : ℝ) * log 2 := by
  let h := n / 2
  have hle : h ≤ n := Nat.div_le_self _ _
  have length : (n : ℝ) / 2 ≤ ((n - h : ℕ) : ℝ) := by
    have twice : (2 * h : ℕ) ≤ n := by dsimp [h]; omega
    have twiceReal : 2 * (h : ℝ) ≤ n := by exact_mod_cast twice
    rw [Nat.cast_sub hle]
    linarith
  have base : (n : ℝ) / 2 ≤ (h : ℝ) + 1 := by
    have twice : n ≤ 2 * (h + 1) := by dsimp [h]; omega
    have twiceReal : (n : ℝ) ≤ 2 * ((h : ℝ) + 1) := by exact_mod_cast twice
    linarith
  have largeReal : (4 : ℝ) ≤ n := by exact_mod_cast large
  have nPositive : (0 : ℝ) < n := by linarith
  have logFour := log_le_log (by norm_num : (0 : ℝ) < 4) largeReal
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_two] at logFour
  have logBase := log_le_log (show 0 < (n : ℝ) / 2 by positivity) base
  rw [log_div nPositive.ne' two_ne_zero] at logBase
  have logHalf : log (n : ℝ) / 2 ≤ log ((h : ℝ) + 1) := by linarith
  have powerBound : (h + 1) ^ (n - h) ≤ n.factorial := by
    have bound := Nat.factorial_mul_pow_le_factorial (m := h) (n := n - h)
    rw [Nat.add_sub_of_le hle] at bound
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos h)).trans bound
  have castPowerBound : ((h : ℝ) + 1) ^ (n - h) ≤ (n.factorial : ℝ) := by exact_mod_cast powerBound
  have logPower := log_le_log (by positivity : 0 < ((h : ℝ) + 1) ^ (n - h)) castPowerBound
  rw [log_pow] at logPower
  have castLeaves : (n.factorial : ℝ) ≤ (2 : ℝ) ^ tree.depth := by
    exact_mod_cast comparison_sort_factorial_lower_bound tree allOrders
  have logLeaves := log_le_log (by exact_mod_cast Nat.factorial_pos n : 0 < (n.factorial : ℝ)) castLeaves
  rw [log_pow] at logLeaves
  calc
    (n : ℝ) * log n / 4 = ((n : ℝ) / 2) * (log n / 2) := by ring
    _ ≤ ((n - h : ℕ) : ℝ) * log ((h : ℝ) + 1) :=
      mul_le_mul length logHalf (div_nonneg (log_nonneg (by linarith)) (by norm_num)) (by positivity)
    _ ≤ log (n.factorial : ℝ) := logPower
    _ ≤ (tree.depth : ℝ) * log 2 := logLeaves

theorem merge_sort_correct {α : Type*} [LinearOrder α] (input : List α) :
    (input.mergeSort (· ≤ ·)).SortedLE ∧ (input.mergeSort (· ≤ ·)).Perm input :=
  ⟨List.sortedLE_mergeSort, List.mergeSort_perm input _⟩

def mergeWorkOnPowerOfTwo : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * mergeWorkOnPowerOfTwo k + 2 ^ (k + 1)

theorem merge_work_on_power_of_two (k : ℕ) : mergeWorkOnPowerOfTwo k = k * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mergeWorkOnPowerOfTwo, ih, pow_succ]; ring

end MathTraverse.AlgorithmComplexity
