module

public import LinearAlgebraCore
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace MathTraverse.MatrixEquations

open Matrix

theorem elimination_example (x y z : ℚ) :
    (x + 2 * y + z = 4 ∧ 2 * x + 5 * y + 3 * z = 10 ∧ x + 3 * y + 3 * z = 8) ↔
      (x = 2 ∧ y = 0 ∧ z = 2) := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

variable {K n m : Type*} [Field K] [Fintype n] [DecidableEq n]

theorem invertible_row_transform_preserves_solutions [Fintype m]
    (E : Matrix n n K) (unit : IsUnit E) (A : Matrix n m K) (x : m → K) (b : n → K) :
    (E * A) *ᵥ x = E *ᵥ b ↔ A *ᵥ x = b := by
  rw [← Matrix.mulVec_mulVec]
  exact (Matrix.mulVec_injective_iff_isUnit.mpr unit).eq_iff

theorem determinant_product (A B : Matrix n n K) : (A * B).det = A.det * B.det := Matrix.det_mul _ _

theorem determinant_transpose (A : Matrix n n K) : Aᵀ.det = A.det := Matrix.det_transpose _

theorem determinant_add_row (A : Matrix n n K) (j : n) (u v : n → K) :
    (A.updateRow j (u + v)).det = (A.updateRow j u).det + (A.updateRow j v).det := Matrix.det_updateRow_add _ _ _ _

theorem determinant_scale_row (A : Matrix n n K) (j : n) (s : K) (u : n → K) :
    (A.updateRow j (s • u)).det = s * (A.updateRow j u).det := Matrix.det_updateRow_smul _ _ _ _

theorem determinant_add_other_row (A : Matrix n n K) {i j : n} (different : i ≠ j) (s : K) :
    (A.updateRow i (A i + s • A j)).det = A.det := Matrix.det_updateRow_add_smul_self A different s

theorem determinant_nonzero_iff_invertible (A : Matrix n n K) : A.det ≠ 0 ↔ IsUnit A :=
  isUnit_iff_ne_zero.symm.trans (Matrix.isUnit_iff_isUnit_det A).symm

theorem determinant_nonzero_iff_unique_solution (A : Matrix n n K) :
    A.det ≠ 0 ↔ ∀ b : n → K, ∃! x : n → K, A *ᵥ x = b := by
  rw [determinant_nonzero_iff_invertible]
  constructor
  · intro unit b
    have injective := Matrix.mulVec_injective_iff_isUnit.mpr unit
    obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit b
    exact ⟨x, hx, fun y hy => injective (hy.trans hx.symm)⟩
  · intro solve
    exact Matrix.mulVec_surjective_iff_isUnit.mp fun b => (solve b).exists

theorem inverse_adjugate (A : Matrix n n K) : A⁻¹ = A.det⁻¹ • A.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]

theorem cramer_rule (A : Matrix n n K) (nonzero : A.det ≠ 0) (b : n → K) {x : n → K}
    (solution : A *ᵥ x = b) (j : n) : x j = (A.updateCol j b).det / A.det := by
  let candidate := A.det⁻¹ • A.cramer b
  have solves : A *ᵥ candidate = b := by
    dsimp only [candidate]
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ nonzero, one_smul]
  have equal := (Matrix.mulVec_injective_iff_isUnit.mpr ((determinant_nonzero_iff_invertible A).mp nonzero))
    (solution.trans solves.symm)
  rw [equal]
  simp only [candidate, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, div_eq_mul_inv, mul_comm]

theorem distinct_eigenvectors_independent {V ι : Type*} [AddCommGroup V] [Module K V]
    (f : Module.End K V) (value : ι → K) (distinct : Function.Injective value) (vectors : ι → V)
    (eigenvectors : ∀ i, f.HasEigenvector (value i) (vectors i)) : LinearIndependent K vectors :=
  f.eigenvectors_linearIndependent' value distinct vectors eigenvectors

theorem eigenvectors_form_basis {V ι : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype ι]
    (f : Module.End K V) (value : ι → K) (distinct : Function.Injective value) (vectors : ι → V)
    (eigenvectors : ∀ i, f.HasEigenvector (value i) (vectors i)) (size : Fintype.card ι = Module.finrank K V) :
    ∃ b : Module.Basis ι K V, (b : ι → V) = vectors :=
  MathTraverse.LinearAlgebraCore.independent_family_is_basis _
    (distinct_eigenvectors_independent f value distinct vectors eigenvectors) size

omit [DecidableEq n] in
theorem trace_commutes_product (A B : Matrix n n K) : (A * B).trace = (B * A).trace := Matrix.trace_mul_comm _ _

theorem trace_invariant_under_similarity (A P : Matrix n n K) (unit : IsUnit P) : (P⁻¹ * A * P).trace = A.trace := by
  rw [Matrix.trace_mul_comm _ P, ← mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp unit), one_mul]

theorem eigenvalues_are_charpoly_roots (A : Matrix n n K) (value : K) :
    value ∈ spectrum K A ↔ A.charpoly.eval value = 0 := Matrix.mem_spectrum_iff_isRoot_charpoly

theorem trace_and_determinant_from_roots (A : Matrix n n K) (splits : A.charpoly.Splits) :
    A.trace = A.charpoly.roots.sum ∧ A.det = A.charpoly.roots.prod :=
  ⟨Matrix.trace_eq_sum_roots_charpoly_of_splits splits, Matrix.det_eq_prod_roots_charpoly_of_splits splits⟩

theorem cayley_hamilton (A : Matrix n n K) : Polynomial.aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A

end MathTraverse.MatrixEquations
