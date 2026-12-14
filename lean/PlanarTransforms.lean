module

public import MatrixEquations
public import PlaneArea
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
namespace MathTraverse.CoordinateGeometry

open Matrix

def planarTransform (A : Matrix (Fin 2) (Fin 2) ℝ) (p : Point ℝ) : Point ℝ :=
  ⟨A 0 0 * p.x + A 0 1 * p.y, A 1 0 * p.x + A 1 1 * p.y⟩

theorem planar_matrix_on_basis (A : Matrix (Fin 2) (Fin 2) ℝ) :
    planarTransform A ⟨1, 0⟩ = ⟨A 0 0, A 1 0⟩ ∧ planarTransform A ⟨0, 1⟩ = ⟨A 0 1, A 1 1⟩ := by
  simp [planarTransform]

theorem planar_transform_preserves_affine_lines (A : Matrix (Fin 2) (Fin 2) ℝ) (p q : Point ℝ) (t : ℝ) :
    planarTransform A (along p q t) = along (planarTransform A p) (planarTransform A q) t := by
  unfold planarTransform along
  congr 1 <;> ring

theorem planar_transform_composition (A B : Matrix (Fin 2) (Fin 2) ℝ) (p : Point ℝ) :
    planarTransform (B * A) p = planarTransform B (planarTransform A p) := by
  simp only [planarTransform, Matrix.mul_apply, Fin.sum_univ_two]
  congr 1 <;> ring

noncomputable def planarRotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem planar_rotation_composition (α β : ℝ) : planarRotation α * planarRotation β = planarRotation (α + β) := by
  rw [planarRotation, planarRotation, planarRotation, Matrix.mul_fin_two, Real.cos_add, Real.sin_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem planar_rotation_preserves_squared_distance (θ : ℝ) (p q : Point ℝ) :
    distanceSquared (planarTransform (planarRotation θ) p) (planarTransform (planarRotation θ) q) =
      distanceSquared p q := calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * distanceSquared p q := by
      simp only [planarTransform, planarRotation, distanceSquared, of_apply, cons_val_zero, cons_val_one]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

theorem planar_rotation_determinant (θ : ℝ) : (planarRotation θ).det = 1 := by
  rw [planarRotation, det_fin_two_of]
  linear_combination Real.sin_sq_add_cos_sq θ

theorem inverse_two_by_two_matrix (a b c d : ℝ) :
    IsUnit (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) ↔ a * d - b * c ≠ 0 := by
  rw [← MatrixEquations.determinant_nonzero_iff_invertible, det_fin_two_of]

theorem inverse_two_by_two_matrix_formula (a b c d : ℝ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = (a * d - b * c)⁻¹ • !![d, -b; -c, a] := by
  rw [MatrixEquations.inverse_adjugate, det_fin_two_of, adjugate_fin_two_of]

theorem planar_transform_signed_area (A : Matrix (Fin 2) (Fin 2) ℝ) (p q r : Point ℝ) :
    determinantAt (planarTransform A p) (planarTransform A q) (planarTransform A r) =
      A.det * determinantAt p q r := by
  unfold planarTransform determinantAt
  rw [det_fin_two]
  ring

theorem planar_transform_triangle_area (A : Matrix (Fin 2) (Fin 2) ℝ) (p q r : Point ℝ) :
    triangleArea (planarTransform A p) (planarTransform A q) (planarTransform A r) =
      |A.det| * triangleArea p q r := by
  unfold triangleArea
  rw [planar_transform_signed_area, abs_mul, mul_div_assoc]

end MathTraverse.CoordinateGeometry
