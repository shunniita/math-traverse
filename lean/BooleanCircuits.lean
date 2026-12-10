module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace MathTraverse.BooleanCircuits

inductive Circuit (n : ℕ) where
  | input (i : Fin n)
  | both (left right : Circuit n)
  | either (left right : Circuit n)
  | invert (value : Circuit n)

def Circuit.evaluate {n : ℕ} (assignment : Fin n → Bool) : Circuit n → Bool
  | .input i => assignment i
  | .both left right => left.evaluate assignment && right.evaluate assignment
  | .either left right => left.evaluate assignment || right.evaluate assignment
  | .invert value => !(value.evaluate assignment)

def Circuit.truth {n : ℕ} (first : Fin n) : Circuit n := .either (.input first) (.invert (.input first))

def Circuit.falsehood {n : ℕ} (first : Fin n) : Circuit n := .both (.input first) (.invert (.input first))

private theorem eval_all {n : ℕ} (first : Fin n) (a : Fin n → Bool) (gates : List (Circuit n)) :
    (gates.foldr Circuit.both (Circuit.truth first)).evaluate a = true ↔ ∀ g ∈ gates, g.evaluate a = true := by
  induction gates with
  | nil => simp [Circuit.truth, Circuit.evaluate]
  | cons gate rest ih => simp [Circuit.evaluate, ih]

private theorem eval_any {n : ℕ} (first : Fin n) (a : Fin n → Bool) (gates : List (Circuit n)) :
    (gates.foldr Circuit.either (Circuit.falsehood first)).evaluate a = true ↔ ∃ g ∈ gates, g.evaluate a = true := by
  induction gates with
  | nil => simp [Circuit.falsehood, Circuit.evaluate]
  | cons gate rest ih => simp [Circuit.evaluate, ih]

def minterm {n : ℕ} (first : Fin n) (pattern : Fin n → Bool) : Circuit n :=
  (List.ofFn fun i => if pattern i then Circuit.input i else Circuit.invert (Circuit.input i)).foldr
    Circuit.both (Circuit.truth first)

private theorem literal_characterization {n : ℕ} (pattern assignment : Fin n → Bool) (i : Fin n) :
    (if pattern i then Circuit.input i else Circuit.invert (Circuit.input i)).evaluate assignment = true ↔
      assignment i = pattern i := by
  cases pattern i <;> simp [Circuit.evaluate]

theorem minterm_characterization {n : ℕ} (first : Fin n) (pattern assignment : Fin n → Bool) :
    (minterm first pattern).evaluate assignment = true ↔ assignment = pattern := by
  rw [minterm, eval_all]
  constructor
  · intro allLiterals
    funext i
    exact (literal_characterization pattern assignment i).mp (allLiterals _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · rintro rfl gate member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact (literal_characterization assignment assignment i).mpr rfl

noncomputable def truthTableCircuit {n : ℕ} (first : Fin n) (f : (Fin n → Bool) → Bool) : Circuit n :=
  let inputs := (Finset.univ.filter fun p => f p).toList
  (inputs.map (minterm first)).foldr Circuit.either (Circuit.falsehood first)

theorem truth_table_representation {n : ℕ} (first : Fin n) (f : (Fin n → Bool) → Bool) (a : Fin n → Bool) :
    (truthTableCircuit first f).evaluate a = f a := by
  apply Bool.eq_iff_iff.mpr
  rw [truthTableCircuit, eval_any]
  constructor
  · rintro ⟨gate, member, evaluates⟩
    obtain ⟨pattern, included, rfl⟩ := List.mem_map.mp member
    have exactPattern := (minterm_characterization first pattern a).mp evaluates
    subst pattern
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp included)).2
  · intro evaluates
    have member : a ∈ (Finset.univ.filter fun p => f p).toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ a, evaluates⟩)
    exact ⟨minterm first a, List.mem_map.mpr ⟨a, member, rfl⟩, (minterm_characterization first a a).mpr rfl⟩

inductive NandCircuit (n : ℕ) where
  | input (i : Fin n)
  | nand (left right : NandCircuit n)

def NandCircuit.evaluate {n : ℕ} (assignment : Fin n → Bool) : NandCircuit n → Bool
  | .input i => assignment i
  | .nand left right => !(left.evaluate assignment && right.evaluate assignment)

def Circuit.toNand {n : ℕ} : Circuit n → NandCircuit n
  | .input i => .input i
  | .invert g => .nand g.toNand g.toNand
  | .both left right =>
    let neg := NandCircuit.nand left.toNand right.toNand
    .nand neg neg
  | .either left right => .nand (.nand left.toNand left.toNand) (.nand right.toNand right.toNand)

theorem nand_translation_evaluates {n : ℕ} (gate : Circuit n) (a : Fin n → Bool) :
    gate.toNand.evaluate a = gate.evaluate a := by
  induction gate with
  | input i => rfl
  | invert g ih => simp [Circuit.toNand, NandCircuit.evaluate, Circuit.evaluate, ih]
  | both l r lh rh => simp [Circuit.toNand, NandCircuit.evaluate, Circuit.evaluate, lh, rh]
  | either l r lh rh => simp [Circuit.toNand, NandCircuit.evaluate, Circuit.evaluate, lh, rh]

theorem nand_complete {n : ℕ} (positive : 0 < n) (f : (Fin n → Bool) → Bool) :
    ∃ c : NandCircuit n, ∀ a, c.evaluate a = f a := by
  let first : Fin n := ⟨0, positive⟩
  refine ⟨(truthTableCircuit first f).toNand, fun a => ?_⟩
  exact (nand_translation_evaluates _ _).trans (truth_table_representation first f a)

end MathTraverse.BooleanCircuits
