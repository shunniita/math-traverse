module

public import Mathlib.Logic.Relation
public import Mathlib.Order.Extension.Linear

@[expose] public section
namespace MathTraverse.TwoSat

abbrev Literal (α : Type*) := α × Bool
abbrev Clause (α : Type*) := Literal α × Literal α

def flip {α : Type*} (x : Literal α) : Literal α := (x.1, !x.2)

@[simp] theorem flip_flip {α : Type*} (x : Literal α) : flip (flip x) = x := by
  cases x
  simp [flip]

def TrueUnder {α : Type*} (assignment : α → Bool) (x : Literal α) : Prop := assignment x.1 = x.2

theorem trueUnder_flip {α : Type*} (assignment : α → Bool) (x : Literal α) :
    TrueUnder assignment (flip x) ↔ ¬ TrueUnder assignment x := by
  rcases x with ⟨variableName, sign⟩
  cases sign <;> cases h : assignment variableName <;> simp [TrueUnder, flip, h]

def Satisfies {α : Type*} (clauses : Set (Clause α)) (assignment : α → Bool) : Prop :=
  ∀ a b : Literal α, (a, b) ∈ clauses → TrueUnder assignment a ∨ TrueUnder assignment b

def Edge {α : Type*} (clauses : Set (Clause α)) (x y : Literal α) : Prop :=
  (flip x, y) ∈ clauses ∨ (y, flip x) ∈ clauses

abbrev Reachable {α : Type*} (clauses : Set (Clause α)) := Relation.ReflTransGen (Edge clauses)

theorem edge_contraposition {α : Type*} {clauses : Set (Clause α)} {x y : Literal α}
    (edge : Edge clauses x y) : Edge clauses (flip y) (flip x) := by
  simpa only [Edge, flip_flip] using Or.symm edge

theorem reachability_contraposition {α : Type*} {clauses : Set (Clause α)} {x y : Literal α}
    (path : Reachable clauses x y) : Reachable clauses (flip y) (flip x) := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.head (edge_contraposition edge)

theorem satisfies_iff_closed {α : Type*} {clauses : Set (Clause α)} {assignment : α → Bool} :
    Satisfies clauses assignment ↔
      ∀ {x y}, Edge clauses x y → TrueUnder assignment x → TrueUnder assignment y := by
  constructor
  · intro satisfies x y edge xTrue
    have flipFalse := fun h => (trueUnder_flip assignment x).mp h xTrue
    rcases edge with first | second
    · exact (satisfies (flip x) y first).resolve_left flipFalse
    · exact (satisfies y (flip x) second).resolve_right flipFalse
  · intro closed a b clause
    by_cases aTrue : TrueUnder assignment a
    · exact Or.inl aTrue
    · exact Or.inr (closed (x := flip a) (y := b) (Or.inl (by simpa only [flip_flip] using clause))
        ((trueUnder_flip assignment a).mpr aTrue))

theorem satisfiable_iff_no_opposite_in_component {α : Type*} (clauses : Set (Clause α)) :
    (∃ assignment, Satisfies clauses assignment) ↔
      ∀ x, ¬ (Reachable clauses x (flip x) ∧ Reachable clauses (flip x) x) := by
  classical
  constructor
  · rintro ⟨assignment, satisfies⟩ x ⟨forward, backward⟩
    have preserves {a b : Literal α} (path : Reachable clauses a b) (truth : TrueUnder assignment a) :
        TrueUnder assignment b := by
      induction path with
      | refl => exact truth
      | tail _ edge ih => exact satisfies_iff_closed.mp satisfies edge ih
    by_cases xTrue : TrueUnder assignment x
    · exact (trueUnder_flip assignment x).mp (preserves forward xTrue) xTrue
    · exact xTrue (preserves backward ((trueUnder_flip assignment x).mpr xTrue))
  · intro separates
    let : Preorder (Literal α) := {
      le := Reachable clauses
      le_refl _ := .refl
      le_trans _ _ _ first second := first.trans second }
    let component := toAntisymmetrization (α := Literal α) (· ≤ ·)
    let rank := fun x => toLinearExtension (component x)
    have ordered {x y : Literal α} (path : Reachable clauses x y) : rank x ≤ rank y :=
      toLinearExtension.monotone (toAntisymmetrization_mono (show x ≤ y from path))
    have distinct (x : Literal α) : rank x ≠ rank (flip x) := by
      intro eq
      exact separates x ((toAntisymmetrization_eq (· ≤ ·) x (flip x)).mp eq)
    let assignment : α → Bool := fun v => decide (rank (v, false) < rank (v, true))
    have chosen (x : Literal α) : TrueUnder assignment x ↔ rank (flip x) < rank x := by
      rcases x with ⟨v, sign⟩
      cases sign
      · change decide (rank (v, false) < rank (v, true)) = false ↔ rank (v, true) < rank (v, false)
        rw [decide_eq_false_iff_not]
        exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (distinct (v, true)), not_lt_of_gt⟩
      · change decide (rank (v, false) < rank (v, true)) = true ↔ rank (v, false) < rank (v, true)
        exact decide_eq_true_iff
    refine ⟨assignment, satisfies_iff_closed.mpr ?_⟩
    intro x y edge xTrue
    have forward := ordered (Relation.ReflTransGen.single edge)
    have backward := ordered (Relation.ReflTransGen.single (edge_contraposition edge))
    exact (chosen y).mpr (lt_of_le_of_lt backward (lt_of_lt_of_le ((chosen x).mp xTrue) forward))

end MathTraverse.TwoSat
