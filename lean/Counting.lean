module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace MathTraverse.Counting

open Finset

theorem count_disjoint_alternatives (A B : Type*) [Fintype A] [Fintype B] :
    Fintype.card (A ⊕ B) = Fintype.card A + Fintype.card B := Fintype.card_sum

theorem count_two_choices (A B : Type*) [Fintype A] [Fintype B] :
    Fintype.card (A × B) = Fintype.card A * Fintype.card B := Fintype.card_prod _ _

theorem count_ordered_with_replacement (n k : ℕ) : Fintype.card (Fin k → Fin n) = n ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem count_ordered_without_replacement (n k : ℕ) : Fintype.card (Fin k ↪ Fin n) = n.descFactorial k := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

theorem count_unordered_distinct {A : Type*} [DecidableEq A] (s : Finset A) (k : ℕ) :
    (s.powersetCard k).card = s.card.choose k := Finset.card_powersetCard _ _

theorem choose_formula {n k : ℕ} (inside : k ≤ n) :
    n.choose k = n.descFactorial k / k.factorial ∧
    n.choose k = n.factorial / (k.factorial * (n - k).factorial) := by
  exact ⟨Nat.choose_eq_descFactorial_div_factorial n k, Nat.choose_eq_factorial_div_factorial inside⟩

theorem count_unordered_with_replacement (n k : ℕ) : Fintype.card (Sym (Fin n) k) = (n + k - 1).choose k := by
  simpa only [Fintype.card_fin, add_comm k n] using (Sym.card_sym_eq_choose (α := Fin n) k)

theorem pigeonhole {A B : Type*} [Fintype A] [Fintype B] (larger : Fintype.card B < Fintype.card A) (f : A → B) :
    ∃ i j : A, i ≠ j ∧ f i = f j := by
  classical
  by_contra noCollision
  have injective : Function.Injective f := by
    intro i j equal
    by_contra different
    exact noCollision ⟨i, j, different, equal⟩
  exact (not_le_of_gt larger) (Fintype.card_le_of_injective f injective)

theorem inclusion_exclusion_two {A : Type*} [DecidableEq A] (s t : Finset A) :
    ((s ∪ t).card : ℤ) = (s.card : ℤ) + (t.card : ℤ) - ((s ∩ t).card : ℤ) := by
  have equality : ((s ∪ t).card : ℤ) + ((s ∩ t).card : ℤ) = (s.card : ℤ) + (t.card : ℤ) := by
    exact_mod_cast card_union_add_card_inter s t
  omega

theorem inclusion_exclusion_three {A : Type*} [DecidableEq A] (s t u : Finset A) :
    ((s ∪ t ∪ u).card : ℤ) =
      (s.card : ℤ) + (t.card : ℤ) + (u.card : ℤ) - ((s ∩ t).card : ℤ) - ((t ∩ u).card : ℤ) -
        ((s ∩ u).card : ℤ) + ((s ∩ t ∩ u).card : ℤ) := by
  have split : (s ∪ t) ∩ u = (s ∩ u) ∪ (t ∩ u) := by
    ext x
    simp only [mem_inter, mem_union]
    tauto
  have shared : (s ∩ u) ∩ (t ∩ u) = s ∩ t ∩ u := by
    ext x
    simp only [mem_inter]
    tauto
  rw [inclusion_exclusion_two (s ∪ t) u, inclusion_exclusion_two s t, split,
    inclusion_exclusion_two (s ∩ u) (t ∩ u), shared]
  omega

def birthdayCollision (days guests : ℕ) : ℚ :=
  1 - (days.descFactorial guests : ℚ) / (days : ℚ) ^ guests

theorem birthday_collision_from_cardinalities (days guests : ℕ) :
    birthdayCollision days guests =
      1 - (Fintype.card (Fin guests ↪ Fin days) : ℚ) / (Fintype.card (Fin guests → Fin days) : ℚ) := by
  rw [count_ordered_without_replacement, count_ordered_with_replacement, Nat.cast_pow]
  rfl

theorem birthday_23_threshold : birthdayCollision 365 22 < (1 / 2 : ℚ) ∧
    (1 / 2 : ℚ) < birthdayCollision 365 23 := by
  unfold birthdayCollision
  decide +kernel

end MathTraverse.Counting
