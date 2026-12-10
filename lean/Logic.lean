module

@[expose] public section

namespace MathTraverse.Logic

theorem contrapositive {P Q : Prop} : (P → Q) ↔ (¬ Q → ¬ P) := by
  constructor
  · exact fun impl notQ p => notQ (impl p)
  · intro impl p
    exact Classical.byContradiction (fun notQ => impl notQ p)

theorem not_and_iff {P Q : Prop} : ¬ (P ∧ Q) ↔ ¬ P ∨ ¬ Q := by
  constructor
  · intro h
    classical
    by_cases p : P
    · exact Or.inr (fun q => h ⟨p, q⟩)
    · exact Or.inl p
  · intro h ⟨p, q⟩
    exact h.elim (fun hp => hp p) (fun hq => hq q)

theorem not_or_iff {P Q : Prop} : ¬ (P ∨ Q) ↔ ¬ P ∧ ¬ Q := by
  constructor
  · intro h
    exact ⟨fun p => h (.inl p), fun q => h (.inr q)⟩
  · intro ⟨hp, hq⟩ h
    exact h.elim hp hq

theorem not_forall_iff_exists_not {A : Type u} (P : A → Prop) :
    (¬ ∀ a, P a) ↔ ∃ a, ¬ P a := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro noCounterexample
    apply h
    intro a
    exact Classical.byContradiction (fun notP => noCounterexample ⟨a, notP⟩)
  · intro ⟨a, notP⟩ all
    exact notP (all a)

theorem not_exists_iff_forall_not {A : Type u} (P : A → Prop) :
    (¬ ∃ a, P a) ↔ ∀ a, ¬ P a := by
  constructor
  · exact fun h a p => h ⟨a, p⟩
  · intro h ⟨a, p⟩
    exact h a p

end MathTraverse.Logic
