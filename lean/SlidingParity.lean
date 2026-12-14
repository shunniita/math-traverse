module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace MathTraverse.SlidingParity

abbrev Position := Fin 4 × Fin 4

def checkerColor (p : Position) : Bool := decide ((p.1.val + p.2.val) % 2 = 0)

def Neighbor (p q : Position) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

theorem neighbor_changes_color {p q : Position} (neighbor : Neighbor p q) : checkerColor p ≠ checkerColor q := by
  unfold checkerColor
  simp only [ne_eq, decide_eq_decide]
  rcases neighbor with ⟨row, column⟩ | ⟨column, row⟩
  · rw [row]
    rcases column with step | step <;> omega
  · rw [column]
    rcases row with step | step <;> omega

inductive Reachable (blank : Position) : Equiv.Perm Position → Prop where
  | start : Reachable blank 1
  | step {state : Equiv.Perm Position} {target : Position}
      (before : Reachable blank state) (neighbor : Neighbor (state blank) target) :
      Reachable blank (Equiv.swap (state blank) target * state)

theorem sign_determined_by_blank_color {blank : Position} {p : Equiv.Perm Position}
    (path : Reachable blank p) :
    Equiv.Perm.sign p = if checkerColor (p blank) = checkerColor blank then 1 else -1 := by
  induction path with
  | start => simp
  | @step state target before neighbor ih =>
      have changes := neighbor_changes_color neighbor
      have distinct : state blank ≠ target := fun eq => changes (congrArg checkerColor eq)
      have newBlank : (Equiv.swap (state blank) target * state) blank = target :=
        Equiv.swap_apply_left _ _
      rw [map_mul, Equiv.Perm.sign_swap distinct, ih, newBlank]
      cases oldColor : checkerColor (state blank) <;> cases targetColor : checkerColor target <;>
        cases blankColor : checkerColor blank <;> simp_all

theorem swapping_two_tiles_with_blank_fixed_is_unreachable {blank first second : Position}
    (firstTile : blank ≠ first) (secondTile : blank ≠ second) (distinct : first ≠ second) :
    ¬ Reachable blank (Equiv.swap first second) := by
  intro path
  have sign := sign_determined_by_blank_color path
  rw [Equiv.Perm.sign_swap distinct, Equiv.swap_apply_of_ne_of_ne firstTile secondTile, ite_eq_left rfl] at sign
  have integerSign := congrArg (fun s : ℤˣ => (s : ℤ)) sign
  norm_num at integerSign

end MathTraverse.SlidingParity
