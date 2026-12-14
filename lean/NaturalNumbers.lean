module

@[expose] public section

namespace MathTraverse

inductive Natural where
  | zero : Natural
  | succ : Natural → Natural

def add (a : Natural) : Natural → Natural
  | .zero => a
  | .succ b => .succ (add a b)

def one : Natural := .succ .zero
def two : Natural := .succ one

theorem succ_ne_zero (n : Natural) : Natural.succ n ≠ .zero := by
  intro h
  cases h

theorem succ_injective {m n : Natural} (h : Natural.succ m = .succ n) : m = n := by
  cases h
  rfl

theorem induction_principle (P : Natural → Prop)
    (base : P .zero) (step : ∀ n, P n → P (.succ n)) (n : Natural) : P n := by
  induction n with
  | zero => exact base
  | succ n ih => exact step n ih

def iterate {X : Type} (initial : X) (step : X → X) : Natural → X
  | .zero => initial
  | .succ n => step (iterate initial step n)

theorem primitive_recursion {X : Type} (initial : X) (step : X → X) :
    ∃ f : Natural → X,
      f .zero = initial ∧ (∀ n, f (.succ n) = step (f n)) ∧
      ∀ g : Natural → X, g .zero = initial →
        (∀ n, g (.succ n) = step (g n)) → ∀ n, g n = f n := by
  refine ⟨iterate initial step, rfl, fun _ => rfl, ?_⟩
  intro g base next n
  induction n with
  | zero => exact base
  | succ n ih =>
    calc
      g (.succ n) = step (g n) := next n
      _ = step (iterate initial step n) := congrArg step ih
      _ = iterate initial step (.succ n) := rfl

theorem zero_add (n : Natural) : add .zero n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      add .zero (.succ n) = .succ (add .zero n) := rfl
      _ = .succ n := congrArg Natural.succ ih

theorem add_one (n : Natural) : add n one = .succ n := rfl

theorem one_add_one : add one one = two :=
  calc
    add one one = add one (.succ .zero) := rfl
    _ = .succ (add one .zero) := rfl
    _ = .succ one := rfl
    _ = two := rfl

structure NaturalSystem (N : Type) where
  zero : N
  succ : N → N
  induction_principle : ∀ P : N → Prop, P zero →
    (∀ n, P n → P (succ n)) → ∀ n, P n
  recursion : ∀ (X : Type) (initial : X) (step : X → X),
    ∃ f : N → X, f zero = initial ∧ ∀ n, f (succ n) = step (f n)

theorem natural_system_isomorphism {N M : Type}
    (A : NaturalSystem N) (B : NaturalSystem M) :
    ∃ (f : N → M) (g : M → N),
      f A.zero = B.zero ∧ (∀ n, f (A.succ n) = B.succ (f n)) ∧
      g B.zero = A.zero ∧ (∀ n, g (B.succ n) = A.succ (g n)) ∧
      (∀ n, g (f n) = n) ∧ (∀ m, f (g m) = m) := by
  obtain ⟨f, fzero, fsucc⟩ := A.recursion M B.zero B.succ
  obtain ⟨g, gzero, gsucc⟩ := B.recursion N A.zero A.succ
  refine ⟨f, g, fzero, fsucc, gzero, gsucc, ?_, ?_⟩
  · apply A.induction_principle (fun n => g (f n) = n)
    · rw [fzero, gzero]
    · intro n ih
      rw [fsucc, gsucc, ih]
  · apply B.induction_principle (fun m => f (g m) = m)
    · rw [gzero, fzero]
    · intro m ih
      rw [gsucc, fsucc, ih]

theorem add_assoc (a b c : Natural) : add (add a b) c = add a (add b c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact congrArg Natural.succ ih

theorem succ_add (a b : Natural) : add (.succ a) b = .succ (add a b) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Natural.succ ih

theorem add_comm (a b : Natural) : add a b = add b a := by
  induction b with
  | zero => exact (zero_add a).symm
  | succ b ih =>
    calc
      add a (.succ b) = .succ (add a b) := rfl
      _ = .succ (add b a) := congrArg Natural.succ ih
      _ = add (.succ b) a := (succ_add b a).symm

theorem add_right_cancel (a b c : Natural) (h : add a c = add b c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (succ_injective h)

end MathTraverse
