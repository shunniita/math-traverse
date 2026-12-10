module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Tactic.Group

@[expose] public section
namespace MathTraverse.GroupTheoryCore

open scoped Pointwise

variable {G H : Type*} [Group G] [Group H]

theorem identity_unique {e : G} (leftIdentity : ∀ g : G, e * g = g) : e = 1 := by
  simpa only [mul_one] using leftIdentity 1

theorem inverse_unique {g u : G} (rightInverse : g * u = 1) : u = g⁻¹ := by
  calc
    u = g⁻¹ * (g * u) := by group
    _ = g⁻¹ := by rw [rightInverse, mul_one]

theorem left_cancellation (g a b : G) : g * a = g * b ↔ a = b := mul_left_cancel_iff

theorem right_cancellation (g a b : G) : a * g = b * g ↔ a = b := mul_right_cancel_iff

theorem permutations_need_not_commute :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
  intro equal
  have evaluations := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) equal
  exact (by decide :
    (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 ≠
      (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0) evaluations

theorem coset_eq_iff (S : Subgroup G) (a b : G) :
    a • (S : Set G) = b • (S : Set G) ↔ a⁻¹ * b ∈ S := leftCoset_eq_iff S

theorem cosets_equal_or_disjoint (S : Subgroup G) (a b : G) :
    a • (S : Set G) = b • (S : Set G) ∨ Disjoint (a • (S : Set G)) (b • (S : Set G)) := by
  by_cases equal : a • (S : Set G) = b • (S : Set G)
  · exact Or.inl equal
  right
  apply Set.disjoint_left.mpr
  intro x inA inB
  have left : a⁻¹ * x ∈ S := (mem_leftCoset_iff a).mp inA
  have right : b⁻¹ * x ∈ S := (mem_leftCoset_iff b).mp inB
  have product := S.mul_mem left (S.inv_mem right)
  have equality : (a⁻¹ * x) * (b⁻¹ * x)⁻¹ = a⁻¹ * b := by group
  rw [equality] at product
  exact equal ((coset_eq_iff S a b).mpr product)

def coset_equiv_subgroup (S : Subgroup G) (a : G) : (a • (S : Set G) : Set G) ≃ S :=
  Subgroup.leftCosetEquivSubgroup a

theorem lagrange [Finite G] (S : Subgroup G) : Nat.card S ∣ Nat.card G ∧ Nat.card S * S.index = Nat.card G :=
  ⟨Subgroup.card_subgroup_dvd_card S, S.card_mul_index⟩

theorem element_order_divides_group_order [Finite G] (g : G) :
    orderOf g ∣ Nat.card G ∧ g ^ Nat.card G = 1 :=
  ⟨orderOf_dvd_natCard g, orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard g)⟩

noncomputable def prime_order_iso_zmod {p : ℕ} (prime : p.Prime) (cardinality : Nat.card G = p) :
    G ≃* Multiplicative (ZMod p) := by
  letI : Fact p.Prime := ⟨prime⟩
  rw [← cardinality]
  exact (zmodCyclicMulEquiv (isCyclic_of_prime_card cardinality)).symm

theorem hom_injective_iff_kernel_trivial (f : G →* H) : Function.Injective f ↔ f.ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff f).symm

theorem quotient_product (S : Subgroup G) [S.Normal] (a b : G) :
    (QuotientGroup.mk (a * b) : G ⧸ S) = QuotientGroup.mk a * QuotientGroup.mk b := QuotientGroup.mk_mul S a b

noncomputable def first_group_isomorphism (f : G →* H) : G ⧸ f.ker ≃* f.range := QuotientGroup.quotientKerEquivRange f

theorem first_group_isomorphism_on_cosets (f : G →* H) (a : G) :
    (first_group_isomorphism f (QuotientGroup.mk a) : H) = f a := rfl

noncomputable def infinite_cyclic_group [Infinite G] [IsCyclic G] : G ≃* Multiplicative ℤ :=
  intCyclicMulEquiv.symm

noncomputable def finite_cyclic_group [Finite G] (cyclic : IsCyclic G) : G ≃* Multiplicative (ZMod (Nat.card G)) :=
  (zmodCyclicMulEquiv cyclic).symm

theorem subgroup_of_cyclic_is_cyclic [IsCyclic G] (S : Subgroup G) : IsCyclic S := inferInstance

theorem permutation_cycle_decomposition {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ cycles : List (Equiv.Perm (Fin n)), cycles.prod = σ ∧
      (∀ cycle ∈ cycles, cycle.IsCycle) ∧ cycles.Pairwise Equiv.Perm.Disjoint := by
  exact ⟨(σ.cycleFactors).val, (σ.cycleFactors).property⟩

theorem permutation_cycle_decomposition_unique {n : ℕ} {left right : List (Equiv.Perm (Fin n))}
    (same : left.prod = right.prod) (leftCycles : ∀ cycle ∈ left, cycle.IsCycle)
    (rightCycles : ∀ cycle ∈ right, cycle.IsCycle) (leftDisjoint : left.Pairwise Equiv.Perm.Disjoint)
    (rightDisjoint : right.Pairwise Equiv.Perm.Disjoint) : left.Perm right :=
  Equiv.Perm.list_cycles_perm_list_cycles same leftCycles rightCycles leftDisjoint rightDisjoint

theorem permutation_sign_from_transpositions {n : ℕ} {swaps : List (Equiv.Perm (Fin n))}
    (transpositions : ∀ swap ∈ swaps, swap.IsSwap) : Equiv.Perm.sign swaps.prod = (-1) ^ swaps.length :=
  Equiv.Perm.sign_prod_list_swap transpositions

theorem alternating_group_simple {n : ℕ} (size : 5 ≤ n) : IsSimpleGroup (alternatingGroup (Fin n)) :=
  alternatingGroup.isSimpleGroup (by simpa only [Nat.card_fin] using size)

theorem alternating_group_size {n : ℕ} (size : 2 ≤ n) :
    Nat.card (alternatingGroup (Fin n)) = n.factorial / 2 := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr size
  simpa only [Nat.card_fin] using nat_card_alternatingGroup (α := Fin n)

def left_regular_representation (G : Type*) [Group G] : G →* Equiv.Perm G where
  toFun x := Equiv.mulLeft x
  map_one' := by ext y; exact one_mul y
  map_mul' x y := by ext z; exact mul_assoc x y z

theorem left_regular_representation_injective (G : Type*) [Group G] :
    Function.Injective (left_regular_representation G) := by
  intro a b equal
  have atIdentity := congrArg (fun σ : Equiv.Perm G => σ 1) equal
  change a * 1 = b * 1 at atIdentity
  simpa only [mul_one] using atIdentity

theorem dihedral_relations (n : ℕ) :
    let r : DihedralGroup n := DihedralGroup.r 1
    let s : DihedralGroup n := DihedralGroup.sr 0
    r ^ n = 1 ∧ s ^ 2 = 1 ∧ s * r * s = r⁻¹ := by
  dsimp
  refine ⟨DihedralGroup.r_one_pow_n, ?_, ?_⟩
  · rw [pow_two, DihedralGroup.sr_mul_self]
  · rw [zero_add, zero_sub]

theorem dihedral_order {n : ℕ} [NeZero n] : Fintype.card (DihedralGroup n) = 2 * n := DihedralGroup.card

theorem dihedral_normal_form {n : ℕ} [NeZero n] (g : DihedralGroup n) :
    ∃ k : Fin n, g = (DihedralGroup.r 1) ^ k.val ∨ g = DihedralGroup.sr 0 * (DihedralGroup.r 1) ^ k.val := by
  cases g with
  | r i =>
    refine ⟨⟨i.val, i.val_lt⟩, Or.inl ?_⟩
    rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
  | sr i =>
    refine ⟨⟨i.val, i.val_lt⟩, Or.inr ?_⟩
    rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val, DihedralGroup.sr_mul_r, zero_add]

theorem dihedral_not_commutative {n : ℕ} (size : 3 ≤ n) :
    (DihedralGroup.r 1 : DihedralGroup n) * DihedralGroup.sr 0 ≠ DihedralGroup.sr 0 * DihedralGroup.r 1 := by
  rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, zero_sub, zero_add]
  intro equal
  have excluded := ZMod.neg_one_eq_one_iff.mp (DihedralGroup.sr.inj equal)
  omega

end MathTraverse.GroupTheoryCore
