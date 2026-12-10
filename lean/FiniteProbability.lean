module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace MathTraverse.FiniteProbability

open Finset

structure Distribution (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonnegative : ∀ i, 0 ≤ weight i
  normalized : (∑ i, weight i) = 1

variable {Ω : Type*} [Fintype Ω]

noncomputable def Distribution.prob (p : Distribution Ω) (a : Finset Ω) : ℝ := ∑ i ∈ a, p.weight i

theorem prob_empty (p : Distribution Ω) : p.prob ∅ = 0 := Finset.sum_empty

theorem prob_univ (p : Distribution Ω) : p.prob univ = 1 := p.normalized

theorem prob_nonnegative (p : Distribution Ω) (a : Finset Ω) : 0 ≤ p.prob a :=
  sum_nonneg fun i _ => p.nonnegative i

theorem prob_mono (p : Distribution Ω) {a b : Finset Ω} (subset : a ⊆ b) : p.prob a ≤ p.prob b :=
  sum_le_sum_of_subset_of_nonneg subset (fun i _ _ => p.nonnegative i)

theorem prob_le_one (p : Distribution Ω) (a : Finset Ω) : p.prob a ≤ 1 :=
  (prob_mono p (subset_univ a)).trans_eq (prob_univ p)

noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Distribution Ω where
  weight _ := 1 / (Fintype.card Ω : ℝ)
  nonnegative _ := div_nonneg zero_le_one (Nat.cast_nonneg _)
  normalized := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ 1 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem uniform_prob [Nonempty Ω] (a : Finset Ω) :
    (uniform Ω).prob a = (a.card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [Distribution.prob, uniform, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

variable [DecidableEq Ω]

theorem prob_disjoint_union (p : Distribution Ω) {a b : Finset Ω} (disjoint : Disjoint a b) :
    p.prob (a ∪ b) = p.prob a + p.prob b := sum_union disjoint

theorem prob_union (p : Distribution Ω) (a b : Finset Ω) :
    p.prob (a ∪ b) = p.prob a + p.prob b - p.prob (a ∩ b) := by
  have h := sum_union_inter (s₁ := a) (s₂ := b) (f := p.weight)
  change p.prob (a ∪ b) + p.prob (a ∩ b) = p.prob a + p.prob b at h
  linarith only [h]

theorem prob_compl (p : Distribution Ω) (a : Finset Ω) : p.prob aᶜ = 1 - p.prob a := by
  have h := sum_add_sum_compl a p.weight
  rw [p.normalized] at h
  change p.prob a + p.prob aᶜ = 1 at h
  linarith only [h]

noncomputable def Distribution.cond (p : Distribution Ω) (a b : Finset Ω) : ℝ :=
  p.prob (a ∩ b) / p.prob b

theorem multiplication_rule (p : Distribution Ω) (a b : Finset Ω) (positive : 0 < p.prob b) :
    p.prob (a ∩ b) = p.prob b * p.cond a b :=
  (mul_div_cancel₀ _ positive.ne').symm

theorem chain_rule (p : Distribution Ω) (a b c : Finset Ω) (positive : 0 < p.prob (a ∩ b)) :
    p.prob (a ∩ b ∩ c) = p.prob a * p.cond b a * p.cond c (a ∩ b) := by
  have positiveA : 0 < p.prob a := positive.trans_le (prob_mono p inter_subset_left)
  have ab := multiplication_rule p b a positiveA
  have abc := multiplication_rule p c (a ∩ b) positive
  rw [inter_comm b a] at ab
  rw [inter_comm c (a ∩ b), ab] at abc
  exact abc

private theorem conditional_weights_sum (p : Distribution Ω) (a b : Finset Ω) :
    (∑ i ∈ a, if i ∈ b then p.weight i / p.prob b else 0) = p.cond a b := by
  unfold Distribution.cond Distribution.prob
  have filter : a.filter (· ∈ b) = a ∩ b := by ext i; simp
  rw [← sum_filter, filter, sum_div]

noncomputable def conditioned (p : Distribution Ω) (b : Finset Ω) (positive : 0 < p.prob b) : Distribution Ω where
  weight i := if i ∈ b then p.weight i / p.prob b else 0
  nonnegative i := by split <;> first | exact div_nonneg (p.nonnegative i) positive.le | exact le_rfl
  normalized := by
    rw [conditional_weights_sum, Distribution.cond, univ_inter, div_self positive.ne']

theorem conditioned_prob (p : Distribution Ω) (a b : Finset Ω) (positive : 0 < p.prob b) :
    (conditioned p b positive).prob a = p.cond a b := conditional_weights_sum p a b

def Distribution.Independent (p : Distribution Ω) (a b : Finset Ω) : Prop :=
  p.prob (a ∩ b) = p.prob a * p.prob b

theorem independent_iff_cond (p : Distribution Ω) (a b : Finset Ω) (positive : 0 < p.prob b) :
    p.Independent a b ↔ p.cond a b = p.prob a := by
  unfold Distribution.Independent Distribution.cond
  exact (div_eq_iff positive.ne').symm

theorem exclusive_not_independent (p : Distribution Ω) {a b : Finset Ω} (disjoint : Disjoint a b)
    (positiveA : 0 < p.prob a) (positiveB : 0 < p.prob b) : ¬ p.Independent a b := by
  intro independent
  unfold Distribution.Independent at independent
  rw [disjoint_iff_inter_eq_empty.mp disjoint, prob_empty] at independent
  exact (mul_pos positiveA positiveB).ne' independent.symm

theorem prob_partition {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Distribution Ω) (a : Finset Ω)
    (cells : ι → Finset Ω) (cover : (univ : Finset ι).biUnion cells = univ)
    (disjoint : Pairwise fun i j => Disjoint (cells i) (cells j)) :
    p.prob a = ∑ i, p.prob (a ∩ cells i) := by
  have restricted : (univ : Finset ι).biUnion (fun i => a ∩ cells i) = a := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    constructor
    · rintro ⟨i, ha, _⟩
      exact ha
    · intro ha
      have inUnion : x ∈ (univ : Finset ι).biUnion cells := by rw [cover]; exact mem_univ x
      obtain ⟨i, _, hx⟩ := mem_biUnion.mp inUnion
      exact ⟨i, ha, hx⟩
  have cellDisjoint : ((univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => a ∩ cells i) := by
    intro i _ j _ ne
    exact (disjoint ne).mono inter_subset_right inter_subset_right
  calc
    p.prob a = p.prob ((univ : Finset ι).biUnion (fun i => a ∩ cells i)) := congrArg p.prob restricted.symm
    _ = _ := sum_biUnion cellDisjoint

theorem law_total_probability {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Distribution Ω) (a : Finset Ω)
    (cells : ι → Finset Ω) (cover : (univ : Finset ι).biUnion cells = univ)
    (disjoint : Pairwise fun i j => Disjoint (cells i) (cells j)) (positive : ∀ i, 0 < p.prob (cells i)) :
    p.prob a = ∑ i, p.prob (cells i) * p.cond a (cells i) := by
  rw [prob_partition p a cells cover disjoint]
  exact sum_congr rfl fun i _ => multiplication_rule p a (cells i) (positive i)

theorem bayes {ι : Type*} [Fintype ι] [DecidableEq ι] (p : Distribution Ω) (a : Finset Ω)
    (cells : ι → Finset Ω) (cover : (univ : Finset ι).biUnion cells = univ)
    (disjoint : Pairwise fun i j => Disjoint (cells i) (cells j)) (positive : ∀ i, 0 < p.prob (cells i))
    (_evidence : 0 < p.prob a) (k : ι) :
    p.cond (cells k) a = p.prob (cells k) * p.cond a (cells k) / (∑ i, p.prob (cells i) * p.cond a (cells i)) := by
  rw [← law_total_probability p a cells cover disjoint positive, ← multiplication_rule p a (cells k) (positive k),
    Distribution.cond, inter_comm]

theorem die_independence_examples :
    let evens : Finset (Fin 6) := {1, 3, 5}
    let atMostTwo : Finset (Fin 6) := {0, 1}
    let atMostThree : Finset (Fin 6) := {0, 1, 2}
    (uniform (Fin 6)).Independent evens atMostTwo ∧ ¬ (uniform (Fin 6)).Independent evens atMostThree := by
  intro evens atMostTwo atMostThree
  have countEven : evens.card = 3 := by decide +revert
  have countTwo : atMostTwo.card = 2 := by decide +revert
  have countThree : atMostThree.card = 3 := by decide +revert
  have countOfTwo : (evens ∩ atMostTwo).card = 1 := by decide +revert
  have countOfThree : (evens ∩ atMostThree).card = 1 := by decide +revert
  norm_num [Distribution.Independent, uniform_prob, Fintype.card_fin, countEven, countTwo, countThree,
    countOfTwo, countOfThree]

/-- The player chose door 1. The first coordinate labels the prize door (0,1,2);
the second is the host's fair tie-break when the prize is behind door 1. -/
theorem monty_hall_switch :
    let outcomes := uniform (Fin 3 × Bool)
    let switchWins := univ.filter (fun s : Fin 3 × Bool => s.1 ≠ 0)
    let opensThird := univ.filter (fun s : Fin 3 × Bool => s.1 = 1 ∨ (s.1 = 0 ∧ s.2 = true))
    outcomes.prob switchWins = 2 / 3 ∧ outcomes.cond switchWins opensThird = 2 / 3 := by
  intro outcomes switchWins opensThird
  have wins : switchWins.card = 4 := by decide +revert
  have opened : opensThird.card = 3 := by decide +revert
  have both : (switchWins ∩ opensThird).card = 2 := by decide +revert
  norm_num [outcomes, Distribution.cond, uniform_prob, wins, opened, both]

end MathTraverse.FiniteProbability
