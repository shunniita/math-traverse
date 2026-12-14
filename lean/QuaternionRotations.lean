module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace MathTraverse.QuaternionRotations

open scoped Quaternion Matrix

def fromScalarVector (a : ℝ) (v : Fin 3 → ℝ) : ℍ[ℝ] := ⟨a, v 0, v 1, v 2⟩

theorem quaternion_product_scalar_vector (a b : ℝ) (v w : Fin 3 → ℝ) :
    fromScalarVector a v * fromScalarVector b w =
      fromScalarVector (a * b - v ⬝ᵥ w) (fun i => a * w i + b * v i + (v ⨯₃ w) i) := by
  apply Quaternion.ext
  all_goals
    simp [fromScalarVector, dotProduct, Fin.sum_univ_three, cross_apply]
    ring

noncomputable def rotor (axis : Fin 3 → ℝ) (θ : ℝ) : ℍ[ℝ] :=
  fromScalarVector (Real.cos (θ / 2)) (fun i => Real.sin (θ / 2) * axis i)

theorem rotor_has_unit_norm (axis : Fin 3 → ℝ) (unit : axis ⬝ᵥ axis = 1) (θ : ℝ) :
    Quaternion.normSq (rotor axis θ) = 1 := by
  simp only [dotProduct, Fin.sum_univ_three] at unit
  rw [Quaternion.normSq_def']
  dsimp [rotor, fromScalarVector]
  linear_combination (Real.sin (θ / 2)) ^ 2 * unit + Real.sin_sq_add_cos_sq (θ / 2)

theorem rotor_inverse_is_conjugate {q : ℍ[ℝ]} (unit : Quaternion.normSq q = 1) : q⁻¹ = star q := by
  have nonzero : q ≠ 0 := by
    intro equal
    rw [equal, map_zero] at unit
    exact zero_ne_one unit
  have product : q * star q = 1 := by rw [Quaternion.self_mul_star, unit]; rfl
  calc
    q⁻¹ = q⁻¹ * (q * star q) := by rw [product, mul_one]
    _ = star q := by rw [← mul_assoc, inv_mul_cancel₀ nonzero, one_mul]

private theorem rotor_sandwich (axis v : Fin 3 → ℝ) (unit : axis ⬝ᵥ axis = 1) (α : ℝ) :
    let q := fromScalarVector (Real.cos α) (fun i => Real.sin α * axis i)
    q * fromScalarVector 0 v * star q =
      fromScalarVector 0 (fun i => Real.cos (2 * α) * v i + Real.sin (2 * α) * (axis ⨯₃ v) i +
        (1 - Real.cos (2 * α)) * (axis ⬝ᵥ v) * axis i) := by
  have trig := Real.sin_sq_add_cos_sq α
  simp only [dotProduct, Fin.sum_univ_three] at unit
  dsimp only
  rw [Real.cos_two_mul', Real.sin_two_mul]
  apply Quaternion.ext
  · simp [fromScalarVector]
    ring
  · simp [fromScalarVector, dotProduct, Fin.sum_univ_three, cross_apply]
    linear_combination -(Real.sin α) ^ 2 * v 0 * unit + (axis 0 * v 0 + axis 1 * v 1 + axis 2 * v 2) * axis 0 * trig
  · simp [fromScalarVector, dotProduct, Fin.sum_univ_three, cross_apply]
    linear_combination -(Real.sin α) ^ 2 * v 1 * unit + (axis 0 * v 0 + axis 1 * v 1 + axis 2 * v 2) * axis 1 * trig
  · simp [fromScalarVector, dotProduct, Fin.sum_univ_three, cross_apply]
    linear_combination -(Real.sin α) ^ 2 * v 2 * unit + (axis 0 * v 0 + axis 1 * v 1 + axis 2 * v 2) * axis 2 * trig

theorem quaternion_rotation_formula (axis v : Fin 3 → ℝ) (unit : axis ⬝ᵥ axis = 1) (θ : ℝ) :
    rotor axis θ * fromScalarVector 0 v * (rotor axis θ)⁻¹ =
      fromScalarVector 0 (fun i => Real.cos θ * v i + Real.sin θ * (axis ⨯₃ v) i +
        (1 - Real.cos θ) * (axis ⬝ᵥ v) * axis i) := by
  rw [rotor_inverse_is_conjugate (rotor_has_unit_norm axis unit θ)]
  simpa only [rotor, show 2 * (θ / 2) = θ by ring] using rotor_sandwich axis v unit (θ / 2)

theorem quaternion_rotation_fixes_axis (axis : Fin 3 → ℝ) (unit : axis ⬝ᵥ axis = 1) (θ : ℝ) :
    rotor axis θ * fromScalarVector 0 axis * (rotor axis θ)⁻¹ = fromScalarVector 0 axis := by
  rw [quaternion_rotation_formula axis axis unit θ, unit, cross_self, mul_one]
  congr 1
  funext i
  simp only [Pi.zero_apply, mul_zero, add_zero]
  ring

theorem quaternion_rotation_preserves_norm {q p : ℍ[ℝ]} (unit : Quaternion.normSq q = 1) :
    Quaternion.normSq (q * p * q⁻¹) = Quaternion.normSq p := by
  rw [rotor_inverse_is_conjugate unit, map_mul, map_mul, Quaternion.normSq_star, unit, one_mul, mul_one]

theorem quaternion_conjugation_sign (q p : ℍ[ℝ]) : (-q) * p * star (-q) = q * p * star q := by
  rw [star_neg, neg_mul, neg_mul_neg]

theorem quaternion_conjugation_composition (p q₁ q₂ : ℍ[ℝ]) :
    q₂ * (q₁ * p * star q₁) * star q₂ = (q₂ * q₁) * p * star (q₂ * q₁) := by
  simp only [star_mul, mul_assoc]

end MathTraverse.QuaternionRotations
