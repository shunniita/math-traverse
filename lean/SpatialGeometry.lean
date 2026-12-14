module

public import OrthogonalGeometry
public import Mathlib.LinearAlgebra.CrossProduct

@[expose] public section
namespace MathTraverse.SpatialGeometry

open scoped Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem perpendicular_to_span_of_two_directions {u v w : E}
    (left : inner ℝ w u = 0) (right : inner ℝ w v = 0) :
    ∀ z ∈ Submodule.span ℝ ({u, v} : Set E), inner ℝ w z = 0 := by
  intro z inside
  induction inside using Submodule.span_induction with
  | mem x hx =>
    have point : x = u ∨ x = v := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
    rcases point with rfl | rfl
    · exact left
    · exact right
  | zero => exact inner_zero_right _
  | add x y _ _ xZero yZero => rw [inner_add_right, xZero, yZero, zero_add]
  | smul c x _ zero => rw [inner_smul_right, zero, mul_zero]

theorem three_perpendiculars (p h q direction : E)
    (planeNormal : inner ℝ (p - h) direction = 0) (projectedNormal : inner ℝ (h - q) direction = 0) :
    inner ℝ (p - q) direction = 0 := by
  rw [← sub_add_sub_cancel p h q, inner_add_left, planeNormal, projectedNormal, zero_add]

theorem cross_product_perpendicular (u v : Fin 3 → ℝ) :
    u ⬝ᵥ (u ⨯₃ v) = 0 ∧ v ⬝ᵥ (u ⨯₃ v) = 0 := ⟨dot_self_cross u v, dot_cross_self u v⟩

theorem regular_polyhedron_face_vertex_parameters {p q : ℕ} (faceSize : 3 ≤ p) (vertexDegree : 3 ≤ q)
    (angleDeficit : (p - 2) * (q - 2) < 4) :
    (p, q) = (3, 3) ∨ (p, q) = (4, 3) ∨ (p, q) = (3, 4) ∨ (p, q) = (5, 3) ∨ (p, q) = (3, 5) := by
  have pBound : p ≤ 5 := by
    have lower : p - 2 ≤ (p - 2) * (q - 2) := by
      simpa only [mul_one] using Nat.mul_le_mul_left (p - 2) (show 1 ≤ q - 2 by omega)
    omega
  have qBound : q ≤ 5 := by
    have lower : q - 2 ≤ (p - 2) * (q - 2) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (q - 2) (show 1 ≤ p - 2 by omega)
    omega
  interval_cases p <;> interval_cases q <;> norm_num at *

theorem regular_polyhedron_counts {p q : ℕ} {V E F : ℤ} (faceSize : 3 ≤ p) (vertexDegree : 3 ≤ q)
    (angleDeficit : (p - 2) * (q - 2) < 4) (euler : V - E + F = 2)
    (faceEdges : p * F = 2 * E) (vertexEdges : q * V = 2 * E) :
    (V, E, F) = (4, 6, 4) ∨ (V, E, F) = (8, 12, 6) ∨ (V, E, F) = (6, 12, 8) ∨
      (V, E, F) = (20, 30, 12) ∨ (V, E, F) = (12, 30, 20) := by
  rcases regular_polyhedron_face_vertex_parameters faceSize vertexDegree angleDeficit with h | h | h | h | h
  all_goals
    obtain ⟨hp, hq⟩ := Prod.mk.inj h
    subst p
    subst q
    norm_num at faceEdges vertexEdges
    simp only [Prod.mk.injEq]
    omega

end MathTraverse.SpatialGeometry
