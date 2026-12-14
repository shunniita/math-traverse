module

public import Lean

@[expose] public section

namespace MathTraverse.Quadratics

open Lean.Grind

variable {R : Type} [Field R]

def discriminant (a b c : R) : R := b ^ 2 - 4 * a * c

private theorem scaled_square (a b c x : R) :
    (2 * a * x + b) ^ 2 - discriminant a b c = 4 * a * (a * x ^ 2 + b * x + c) := by
  unfold discriminant
  grind

variable [IsCharP R 0]

theorem complete_square (a b c x : R) (ha : a ≠ 0) :
    a * x ^ 2 + b * x + c =
      a * (x + b / (2 * a)) ^ 2 - discriminant a b c / (4 * a) := by
  have h₂ : (2 : R) * a ≠ 0 := by grind
  have h₄ : (4 : R) * a ≠ 0 := by grind
  have i₂ := Field.mul_inv_cancel h₂
  have i₄ := Field.mul_inv_cancel h₄
  unfold discriminant
  simp only [Field.div_eq_mul_inv]
  grind

theorem formula (a b c x s : R) (ha : a ≠ 0) (root : s ^ 2 = discriminant a b c) :
    a * x ^ 2 + b * x + c = 0 ↔
      x = (-b + s) / (2 * a) ∨ x = (-b - s) / (2 * a) := by
  have h₂ : (2 : R) * a ≠ 0 := by grind
  have i₂ := Field.mul_inv_cancel h₂
  have h₄ : (4 : R) * a ≠ 0 := by grind
  have identity := scaled_square a b c x
  rw [← root] at identity
  simp only [Field.div_eq_mul_inv]
  constructor
  · intro hz
    have hfactor : (2 * a * x + b - s) * (2 * a * x + b + s) = 0 := by
      rw [hz] at identity
      grind
    have hz' : 2 * a * x + b - s = 0 ∨ 2 * a * x + b + s = 0 := by grind
    rcases hz' with positive | negative
    · left
      have hd := congrArg (fun t => t * (2 * a)⁻¹) positive
      grind
    · right
      have hd := congrArg (fun t => t * (2 * a)⁻¹) negative
      grind
  · intro h
    have hs : (2 * a * x + b) ^ 2 = s ^ 2 := by
      rcases h with positive | negative
      · have hp : 2 * a * x + b = s := by grind
        rw [hp]
      · have hn : 2 * a * x + b = -s := by grind
        rw [hn]
        grind
    grind

theorem scaled_discriminant_eq_root_difference (a b c u v : R)
    (sum : a * (u + v) = -b) (product : a * u * v = c) :
    a ^ 2 * (u - v) ^ 2 = discriminant a b c := by
  unfold discriminant
  have sumSquared := congrArg (fun t => t ^ 2) sum
  have productScaled := congrArg (fun t => 4 * a * t) product
  grind

theorem root_difference (a b c u v : R) (ha : a ≠ 0)
    (sum : a * (u + v) = -b) (product : a * u * v = c) :
    (u - v) ^ 2 = discriminant a b c / a ^ 2 := by
  have h : a ^ 2 ≠ 0 := by grind
  have unit := Field.mul_inv_cancel h
  have identity := scaled_discriminant_eq_root_difference a b c u v sum product
  have normalized := congrArg (fun t => t * (a ^ 2)⁻¹) identity
  rw [Field.div_eq_mul_inv]
  grind

end MathTraverse.Quadratics
