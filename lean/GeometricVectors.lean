module

public import SpatialGeometry
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

@[expose] public section
namespace MathTraverse.GeometricVectors

section Arrows

variable {V : Type*} [AddCommGroup V]

def displacement (arrow : V × V) : V := arrow.2 - arrow.1

theorem same_displacement_iff_translate (p q : V × V) :
    displacement p = displacement q ↔ ∃ v : V, p.1 + v = q.1 ∧ p.2 + v = q.2 := by
  constructor
  · intro same
    refine ⟨q.1 - p.1, by abel, ?_⟩
    calc
      p.2 + (q.1 - p.1) = displacement p + q.1 := by unfold displacement; abel
      _ = q.2 := by rw [same]; unfold displacement; abel
  · rintro ⟨v, start, finish⟩
    unfold displacement
    rw [← start, ← finish]
    abel

def arrowSetoid (V : Type*) [AddCommGroup V] : Setoid (V × V) := Setoid.ker displacement

def displacementEquiv (V : Type*) [AddCommGroup V] : Quotient (arrowSetoid V) ≃ V where
  toFun := Quotient.lift displacement fun _ _ same => same
  invFun v := Quotient.mk _ (0, v)
  left_inv := by
    intro arrow
    induction arrow using Quotient.inductionOn with
    | _ p =>
      apply Quotient.sound
      change displacement (0, displacement p) = displacement p
      simp [displacement]
  right_inv v := sub_zero v

theorem concatenate_displacements (a b c : V) :
    displacement (a, b) + displacement (b, c) = displacement (a, c) := by
  unfold displacement
  abel

end Arrows

section Affine

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem internal_division_formula (a b : V) {m n : ℝ} (positiveM : 0 < m) (positiveN : 0 < n) :
    a + (m / (m + n)) • (b - a) = (m + n)⁻¹ • (n • a + m • b) := by
  have h : m + n ≠ 0 := by positivity
  apply (smul_right_injective V h)
  simp only [smul_add, smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  rw [mul_div_cancel₀ _ h, add_smul]
  abel

theorem centroid_on_median (a b c : V) :
    a + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (b + c) - a) = (1 / 3 : ℝ) • (a + b + c) := by
  module

end Affine

theorem dot_product_from_angle {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : V) : inner ℝ a b = (‖a‖ * ‖b‖) * Real.cos (InnerProductGeometry.angle a b) := by
  rw [mul_comm, InnerProductGeometry.cos_angle_mul_norm_mul_norm]

theorem planar_parallel_iff_determinant {ax ay bx byCoord : ℝ} (nonzero : ax ≠ 0 ∨ ay ≠ 0) :
    (∃ k : ℝ, bx = k * ax ∧ byCoord = k * ay) ↔ ax * byCoord - ay * bx = 0 := by
  constructor
  · rintro ⟨k, rfl, rfl⟩
    ring
  · intro det
    rcases eq_or_ne ax 0 with rfl | axNonzero
    · have ayNonzero := nonzero.resolve_left (fun notZero => notZero rfl)
      have bxZero : bx = 0 := by
        have product : ay * bx = 0 := by linarith
        exact (mul_eq_zero.mp product).resolve_left ayNonzero
      exact ⟨byCoord / ay, by simp [bxZero], (div_mul_cancel₀ _ ayNonzero).symm⟩
    · refine ⟨bx / ax, (div_mul_cancel₀ _ axNonzero).symm, ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff axNonzero]
      linear_combination det

open scoped Matrix

theorem cross_product_lagrange_identity (u v : Fin 3 → ℝ) :
    (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
  rw [cross_dot_cross, dotProduct_comm v u, pow_two]

end MathTraverse.GeometricVectors
