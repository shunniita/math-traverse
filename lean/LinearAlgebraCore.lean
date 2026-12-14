module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
namespace MathTraverse.LinearAlgebraCore

open Module
open scoped BigOperators

variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

theorem mem_span_iff_linear_combination {ι : Type*} [Fintype ι] (vectors : ι → V) (v : V) :
    v ∈ Submodule.span K (Set.range vectors) ↔ ∃ coefficients : ι → K, ∑ i, coefficients i • vectors i = v :=
  Submodule.mem_span_range_iff_exists_fun K

theorem subspace_sum_and_intersection (S T : Submodule K V) (v : V) :
    (v ∈ S ⊔ T ↔ ∃ s ∈ S, ∃ t ∈ T, s + t = v) ∧ (v ∈ S ⊓ T ↔ v ∈ S ∧ v ∈ T) :=
  ⟨Submodule.mem_sup, Iff.rfl⟩

theorem exists_finite_basis [FiniteDimensional K V] : Nonempty (Basis (Fin (finrank K V)) K V) :=
  ⟨Module.finBasis K V⟩

theorem basis_index_card_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Basis ι K V) (c : Basis κ K V) :
    Fintype.card ι = Fintype.card κ := (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis c)

theorem independent_family_is_basis [FiniteDimensional K V] {ι : Type*} [Fintype ι] (vectors : ι → V)
    (independent : LinearIndependent K vectors) (size : Fintype.card ι = finrank K V) :
    ∃ b : Basis ι K V, (b : ι → V) = vectors := by
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' vectors independent size,
    coe_basisOfLinearIndependentOfCardEqFinrank' vectors independent size⟩

theorem spanning_family_is_basis [FiniteDimensional K V] {ι : Type*} [Fintype ι] (vectors : ι → V)
    (spans : Submodule.span K (Set.range vectors) = ⊤) (size : Fintype.card ι = finrank K V) :
    ∃ b : Basis ι K V, (b : ι → V) = vectors :=
  independent_family_is_basis vectors (linearIndependent_of_top_le_span_of_card_le_finrank spans.ge size.le) size

theorem subspace_dimension [FiniteDimensional K V] (S : Submodule K V) :
    finrank K S ≤ finrank K V ∧ (finrank K S = finrank K V ↔ S = ⊤) :=
  ⟨S.finrank_le, ⟨Submodule.eq_top_of_finrank_eq, fun h => h ▸ finrank_top K V⟩⟩

theorem dimension_sum [FiniteDimensional K V] (S T : Submodule K V) :
    finrank K ↥(S ⊔ T) = finrank K S + finrank K T - finrank K ↥(S ⊓ T) := by
  have equation := Submodule.finrank_sup_add_finrank_inf_eq S T
  omega

theorem unique_coordinates {ι : Type*} [Fintype ι] (b : Basis ι K V) (v : V) :
    ∃! coefficients : ι → K, ∑ i, coefficients i • b i = v := by
  refine ⟨b.equivFun v, ?_, ?_⟩
  · change (∑ i, b.equivFun v i • b i) = v
    rw [← b.equivFun_symm_apply, b.equivFun.symm_apply_apply]
  · intro coefficients expansion
    apply b.equivFun.symm.injective
    rw [b.equivFun.symm_apply_apply, b.equivFun_symm_apply]
    exact expansion

theorem unique_linear_extension {ι : Type*} (basis : Basis ι K V) (images : ι → W) :
    ∃! f : V →ₗ[K] W, ∀ i, f (basis i) = images i := by
  refine ⟨basis.constr K images, basis.constr_basis K images, ?_⟩
  intro f h
  exact (basis.constr_eq K fun i => (h i).symm).symm

theorem injective_iff_kernel_zero (f : V →ₗ[K] W) : Function.Injective f ↔ f.ker = ⊥ :=
  LinearMap.ker_eq_bot.symm

theorem rank_nullity [FiniteDimensional K V] (f : V →ₗ[K] W) :
    finrank K V = finrank K f.ker + finrank K f.range := by
  rw [add_comm]
  exact f.finrank_range_add_finrank_ker.symm

theorem matrix_column_coordinates {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (b : Basis ι K V) (c : Basis κ K W) (f : V →ₗ[K] W) (i : κ) (j : ι) :
    f.toMatrix b c i j = c.repr (f (b j)) i := LinearMap.toMatrix_apply b c f i j

theorem composition_matrix {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype η]
    (b : Basis ι K V) (c : Basis κ K W) (d : Basis η K U) (f : V →ₗ[K] W) (g : W →ₗ[K] U) :
    (g.comp f).toMatrix b d = g.toMatrix c d * f.toMatrix b c := LinearMap.toMatrix_comp b c d g f

end MathTraverse.LinearAlgebraCore
