module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
namespace MathTraverse.OrthogonalGeometry

open InnerProductSpace Matrix
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cauchy_schwarz (x y : E) : |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm _ _

theorem cauchy_schwarz_equality {x y : E} (nonzeroX : x ≠ 0) (nonzeroY : y ≠ 0) :
    |inner ℝ x y| = ‖x‖ * ‖y‖ ↔ ∃ t : ℝ, t ≠ 0 ∧ y = t • x := by
  simpa only [Real.norm_eq_abs] using norm_inner_eq_norm_iff (𝕜 := ℝ) nonzeroX nonzeroY

omit [InnerProductSpace ℝ E] in
theorem norm_triangle (x y : E) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _

theorem norm_pythagoras {x y : E} (orthogonal : inner ℝ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real orthogonal

theorem gram_schmidt_preserves_initial_spans {n : ℕ} (vectors : Fin n → E) (k : Fin n) :
    Submodule.span ℝ (gramSchmidt ℝ vectors '' Set.Iic k) = Submodule.span ℝ (vectors '' Set.Iic k) :=
  span_gramSchmidt_Iic ℝ vectors k

theorem gram_schmidt_orthonormal_basis [FiniteDimensional ℝ E] {n : ℕ} (b : Module.Basis (Fin n) ℝ E) :
    ∃ e : OrthonormalBasis (Fin n) ℝ E, ∀ i, e i = gramSchmidtNormed ℝ b i := by
  have size := Module.finrank_eq_card_basis b
  refine ⟨gramSchmidtOrthonormalBasis size b, fun i => ?_⟩
  apply gramSchmidtOrthonormalBasis_apply
  exact (gramSchmidtNormed_linearIndependent b.linearIndependent).ne_zero i

theorem orthogonal_projection_formula {ι : Type*} [Fintype ι] {S : Submodule ℝ E}
    [S.HasOrthogonalProjection] (b : OrthonormalBasis ι ℝ S) (x : E) :
    S.orthogonalProjectionOnto x = ∑ i, (inner ℝ (b i : E) x) • b i := b.orthogonalProjectionOnto_apply_eq_sum x

theorem orthogonal_projection_minimizes_distance (S : Submodule ℝ E) [S.HasOrthogonalProjection] (x : E) (y : S) :
    ‖x - S.starProjection x‖ ≤ ‖x - (y : E)‖ := by
  rw [Submodule.starProjection_minimal (U := S)]
  exact ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩ y

theorem symmetric_endomorphism_has_orthonormal_eigenbasis [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] E) (symmetric : f.IsSymmetric) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (eigenvalues : Fin (Module.finrank ℝ E) → ℝ),
      ∀ i, f (b i) = eigenvalues i • b i :=
  ⟨symmetric.eigenvectorBasis rfl, symmetric.eigenvalues rfl, symmetric.apply_eigenvectorBasis rfl⟩

theorem real_symmetric_matrix_orthogonal_diagonalization {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (symmetric : A.IsSymm) :
    ∃ (Q : Matrix n n ℝ) (eigenvalues : n → ℝ), Qᵀ * Q = 1 ∧ Qᵀ * A * Q = diagonal eigenvalues := by
  have hermitian : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact symmetric
  let U := hermitian.eigenvectorUnitary
  refine ⟨U, hermitian.eigenvalues, ?_, ?_⟩
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_star_mul_self U
  · have h := hermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    change (star (U : Matrix n n ℝ)) * A * (U : Matrix n n ℝ) =
      diagonal (RCLike.ofReal ∘ hermitian.eigenvalues) at h
    simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] using h

theorem conic_discriminant_eq_neg_four_det (a b c : ℝ) :
    b ^ 2 - 4 * a * c = -4 * (!![a, b / 2; b / 2, c]).det := by
  rw [Matrix.det_fin_two_of]
  ring

end MathTraverse.OrthogonalGeometry
