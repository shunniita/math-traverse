module

public import FiniteExpectation
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Sym.Card
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section
namespace MathTraverse.CountingTechniques

open Finset MathTraverse.FiniteProbability

theorem same_number_iff_bijection {A B : Type*} [Fintype A] [Fintype B] :
    Fintype.card A = Fintype.card B ↔ Nonempty (A ≃ B) :=
  ⟨fun h => ⟨Fintype.equivOfCardEq h⟩, fun ⟨e⟩ => Fintype.card_congr e⟩

theorem fewer_iff_injection_with_leftover {A B : Type*} [Fintype A] [Fintype B] :
    Fintype.card A < Fintype.card B ↔ ∃ f : A → B, Function.Injective f ∧ ¬Function.Surjective f := by
  constructor
  · intro smaller
    obtain ⟨embedding⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := B) smaller.le
    refine ⟨embedding, embedding.injective, ?_⟩
    intro onto
    exact (Nat.ne_of_lt smaller) (Fintype.card_congr (Equiv.ofBijective embedding ⟨embedding.injective, onto⟩))
  · rintro ⟨f, oneToOne, missing⟩
    exact Fintype.card_lt_of_injective_not_surjective f oneToOne missing

theorem combinations_with_repetition {α : Type*} [Fintype α] (k : ℕ) [Fintype (Sym α k)] :
    Fintype.card (Sym α k) = (Fintype.card α + k - 1).choose k :=
  Sym.card_sym_eq_choose k

theorem count_nonnegative_balanced_paths (n : ℕ) :
    Fintype.card {p : DyckWord // p.semilength = n} = (2 * n).choose n / (n + 1) :=
  (DyckWord.card_dyckWord_semilength_eq_catalan n).trans (catalan_eq_centralBinom_div n)

theorem burnside_average (G X : Type*) [Group G] [MulAction G X] [Fintype G]
    [∀ g : G, Fintype (MulAction.fixedBy X g)] [Fintype (MulAction.orbitRel.Quotient G X)] :
    (∑ g : G, Fintype.card (MulAction.fixedBy X g)) / Fintype.card G =
      Fintype.card (MulAction.orbitRel.Quotient G X) := by
  rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X,
    Nat.mul_div_cancel _ Fintype.card_pos]

theorem expected_number_of_events {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    (p : Distribution Ω) (events : ι → Finset Ω) :
    p.expect (fun ω => ∑ i, if ω ∈ events i then 1 else 0) = ∑ i, p.prob (events i) := by
  simp only [Distribution.expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_ite, mul_one, mul_zero, Distribution.prob]
  rw [← Finset.sum_filter]
  congr 1
  ext ω
  simp

end MathTraverse.CountingTechniques
