module

public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section
namespace MathTraverse.FieldExtensions

open Polynomial IntermediateField

section Quotients

variable {R S : Type*} [CommRing R] [CommRing S]

theorem quotient_ring_product (I : Ideal R) (a b : R) :
    Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I a * Ideal.Quotient.mk I b := map_mul (Ideal.Quotient.mk I) _ _

noncomputable def first_ring_isomorphism (f : R →+* S) : R ⧸ RingHom.ker f ≃+* f.range :=
  RingHom.quotientKerEquivRange f

theorem first_ring_isomorphism_on_cosets (f : R →+* S) (a : R) :
    (first_ring_isomorphism f (Ideal.Quotient.mk (RingHom.ker f) a) : S) = f a := rfl

theorem quotient_by_prime_is_domain (I : Ideal R) [I.IsPrime] : IsDomain (R ⧸ I) := inferInstance

@[instance_reducible]
noncomputable def quotient_by_maximal_field (I : Ideal R) [I.IsMaximal] : Field (R ⧸ I) := Ideal.Quotient.field I

end Quotients

theorem finite_field_card_prime_power (K : Type*) [Field K] [Fintype K] :
    ∃ p n : ℕ, p.Prime ∧ 0 < n ∧ Fintype.card K = p ^ n := by
  obtain ⟨p, _, n, prime, count⟩ := FiniteField.card' (K := K)
  exact ⟨p, n, prime, n.pos, count⟩

theorem finite_field_prime_power_exists (p n : ℕ) [Fact p.Prime] (positive : 0 < n) :
    Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n positive.ne'

noncomputable def finite_fields_of_same_cardinality (K L : Type*) [Field K] [Field L] [Fintype K] [Fintype L]
    (same : Fintype.card K = Fintype.card L) : K ≃+* L := FiniteField.ringEquivOfCardEq same

theorem finite_subgroups_of_units_cyclic (K : Type*) [Field K] (G : Subgroup Kˣ) [Finite G] : IsCyclic G := inferInstance

section Extensions

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem minimal_polynomial_properties (x : L) (algebraic : IsIntegral K x) :
    Irreducible (minpoly K x) ∧ Polynomial.aeval x (minpoly K x) = 0 ∧
      ∀ f : Polynomial K, Polynomial.aeval x f = 0 → minpoly K x ∣ f :=
  ⟨minpoly.irreducible algebraic, minpoly.aeval K x, fun _ root => minpoly.dvd K x root⟩

theorem simple_extension_degree (x : L) (algebraic : IsIntegral K x) :
    Module.finrank K ↥(IntermediateField.adjoin K {x}) = (minpoly K x).natDegree :=
  IntermediateField.adjoin.finrank algebraic

theorem simple_extension_has_power_basis (x : L) (algebraic : IsIntegral K x) :
    ∃ b : Module.Basis (Fin (minpoly K x).natDegree) K ↥(IntermediateField.adjoin K {x}),
      ∀ i, (b i : L) = x ^ i.val := by
  let p := IntermediateField.adjoin.powerBasis algebraic
  refine ⟨p.basis, fun i => ?_⟩
  calc
    _ = ((p.gen ^ i.val : ↥(IntermediateField.adjoin K {x})) : L) := congrArg Subtype.val (p.basis_eq_pow i)
    _ = _ := by rw [IntermediateField.coe_pow]; rfl

noncomputable def simple_extension_as_polynomial_quotient (x : L) (algebraic : IsIntegral K x) :
    AdjoinRoot (minpoly K x) ≃ₐ[K] ↥(IntermediateField.adjoin K {x}) :=
  IntermediateField.adjoinRootEquivAdjoin K algebraic

theorem extension_degree_product {M : Type*} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    Module.finrank K M = Module.finrank K L * Module.finrank L M := (Module.finrank_mul_finrank K L M).symm

theorem minimal_polynomial_degree_divides [FiniteDimensional K L] (x : L) :
    (minpoly K x).natDegree ∣ Module.finrank K L := by
  let M := IntermediateField.adjoin K {x}
  have algebraic : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  refine ⟨Module.finrank M L, ?_⟩
  rw [extension_degree_product (K := K) (L := M) (M := L), simple_extension_degree x algebraic]

theorem galois_group_cardinality [FiniteDimensional K L] [IsGalois K L] :
    Nat.card (L ≃ₐ[K] L) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L

noncomputable def galois_correspondence [FiniteDimensional K L] [IsGalois K L] :
    IntermediateField K L ≃o (Subgroup (L ≃ₐ[K] L))ᵒᵈ := IsGalois.intermediateFieldEquivSubgroup

theorem no_radical_root_of_nonsolvable_group {x : L} {f : Polynomial K} (irreducible : Irreducible f)
    (root : Polynomial.aeval x f = 0) (nonsolvable : ¬ Group.IsSolvable f.Gal) : x ∉ solvableByRad K L :=
  fun radical => nonsolvable (isSolvable_gal_of_irreducible radical irreducible root)

end Extensions

end MathTraverse.FieldExtensions
