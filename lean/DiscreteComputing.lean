module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Computability.Halting
public import Init.Data.BitVec.Lemmas

@[expose] public section
namespace MathTraverse.DiscreteComputing

open scoped BigOperators

theorem unsigned_encoding_modulo (w x : ℕ) : (BitVec.ofNat w x).toNat = x % 2 ^ w :=
  BitVec.toNat_ofNat x w

theorem unsigned_addition_modulo {w : ℕ} (x y : BitVec w) : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w :=
  BitVec.toNat_add x y

theorem twos_complement_negation {w : ℕ} (x : BitVec w) : -x = ~~~x + 1#w := BitVec.neg_eq_not_add x

theorem twos_complement_signed_bounds {w : ℕ} (x : BitVec (w + 1)) :
    - (2 : ℤ) ^ w ≤ x.toInt ∧ x.toInt < (2 : ℤ) ^ w := by
  simpa only [Nat.add_sub_cancel] using And.intro (BitVec.le_toInt x) (BitVec.toInt_lt (x := x))

theorem signed_minimum_byte : (BitVec.ofNat 8 128).toInt = -128 ∧ (-(BitVec.ofNat 8 128)).toInt = -128 := by
  decide +kernel

variable {V : Type*} (G : SimpleGraph V)

theorem degree_sum_twice_edges [Fintype V] [DecidableRel G.Adj] :
    ∑ v, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

theorem even_number_of_odd_degrees [Fintype V] [DecidableRel G.Adj] :
    Even (Finset.univ.filter fun v => Odd (G.degree v)).card := G.even_card_odd_degree_vertices

theorem tree_iff_connected_edge_count [Finite V] : G.IsTree ↔ G.Connected ∧ Nat.card G.edgeSet + 1 = Nat.card V :=
  G.isTree_iff_connected_and_card

theorem tree_iff_acyclic_edge_count [Finite V] : G.IsTree ↔ G.IsAcyclic ∧ G.edgeSet.ncard + 1 = Nat.card V :=
  G.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card

theorem tree_iff_unique_paths [Nonempty V] : G.IsTree ↔ ∀ v w : V, ∃! p : G.Walk v w, p.IsPath :=
  G.isTree_iff_existsUnique_path.trans (and_iff_right inferInstance)

theorem euler_trail_odd_degree_count [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {u v : V} {p : G.Walk u v}
    (eulerian : p.IsEulerian) :
    Fintype.card {x | Odd (G.degree x)} = 0 ∨ Fintype.card {x | Odd (G.degree x)} = 2 :=
  eulerian.card_odd_degree

theorem closed_euler_trail_even_degree [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {v : V} {p : G.Walk v v}
    (eulerian : p.IsEulerian) (w : V) : Even (G.degree w) :=
  (eulerian.even_degree_iff (w := w)).mpr (fun impossible => False.elim (impossible rfl))

theorem halting_undecidable (input : ℕ) :
    ¬ ComputablePred (fun c : Nat.Partrec.Code => (c.eval input).Dom) := ComputablePred.halting_problem input

theorem halting_semidecidable (input : ℕ) :
    REPred (fun c : Nat.Partrec.Code => (c.eval input).Dom) := ComputablePred.halting_problem_re input

theorem nonhalting_not_semidecidable (input : ℕ) :
    ¬ REPred (fun c : Nat.Partrec.Code => ¬ (c.eval input).Dom) := ComputablePred.halting_problem_not_re input

end MathTraverse.DiscreteComputing
