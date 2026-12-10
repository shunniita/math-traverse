module

public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

@[expose] public section
namespace MathTraverse.CircleInversion

open AffineSubspace EuclideanGeometry Function Set Metric
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem coordinate_bisector_equation (a c x y : ℝ) :
    (x - a) ^ 2 + y ^ 2 = x ^ 2 + (y - c) ^ 2 ↔
      a * (x - a / 2) - c * (y - c / 2) = 0 := by
  constructor <;> intro h <;> linarith

theorem inversion_distance_product {c x : V} (notCenter : x ≠ c) (R : ℝ) :
    dist c x * dist c (inversion c R x) = R ^ 2 := by
  rw [dist_center_inversion, mul_comm, div_mul_cancel₀ _ (dist_ne_zero.mpr notCenter.symm)]

theorem inversion_twice (c x : V) {R : ℝ} (positive : 0 < R) : inversion c R (inversion c R x) = x :=
  inversion_inversion c positive.ne' x

theorem inversion_fixes_sphere_points {c x : V} {R : ℝ} (onSphere : x ∈ sphere c R) :
    inversion c R x = x := inversion_of_mem_sphere onSphere

theorem inversion_preserves_subspace_through_center {c : V} {S : AffineSubspace ℝ V} {R : ℝ}
    (positive : 0 < R) (inside : c ∈ S) : inversion c R '' (S : Set V) = S :=
  image_inversion_affineSubspace_of_mem positive.ne' inside

theorem inversion_perpendicular_bisector_to_sphere {c y : V} {R : ℝ} (positive : 0 < R) (distinct : y ≠ c) :
    inversion c R '' (perpBisector c y : Set V) = sphere (inversion c R y) (R ^ 2 / dist y c) \ {c} :=
  image_inversion_perpBisector positive.ne' distinct

theorem inversion_sphere_through_center_to_perpendicular_bisector {c y : V} {R : ℝ}
    (positive : 0 < R) (distinct : y ≠ c) :
    inversion c R '' (sphere y (dist y c) \ {c}) = (perpBisector c (inversion c R y) : Set V) := by
  let x := inversion c R y
  have notCenter : x ≠ c := by
    intro equal
    exact distinct ((inversion_eq_center positive.ne').mp equal)
  have image := inversion_perpendicular_bisector_to_sphere positive notCenter
  change inversion c R '' (perpBisector c x : Set V) = sphere (inversion c R x) (R ^ 2 / dist x c) \ {c} at image
  rw [show inversion c R x = y from inversion_twice c y positive, show dist x c = R ^ 2 / dist y c from
    dist_inversion_center c y R] at image
  have radii : R ^ 2 / (R ^ 2 / dist y c) = dist y c := by
    field_simp [positive.ne', dist_ne_zero.mpr distinct]
  rw [radii] at image
  rw [← image, image_image, show (fun x => inversion c R (inversion c R x)) = id from
    funext fun p => inversion_twice c p positive, image_id]

theorem inversion_preserves_unoriented_tangent_angle {c x : V} {R : ℝ} (positive : 0 < R) (notCenter : x ≠ c)
    (u v : V) :
    InnerProductGeometry.angle (fderiv ℝ (inversion c R) x u) (fderiv ℝ (inversion c R) x v) =
      InnerProductGeometry.angle u v := by
  rw [(hasFDerivAt_inversion notCenter).fderiv]
  let reflection := (ℝ ∙ (x - c))ᗮ.reflection
  have scalePositive : 0 < (R / dist x c) ^ 2 := sq_pos_of_pos (div_pos positive (dist_pos.mpr notCenter))
  change InnerProductGeometry.angle ((R / dist x c) ^ 2 • reflection u) ((R / dist x c) ^ 2 • reflection v) = _
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ scalePositive,
    InnerProductGeometry.angle_smul_right_of_pos _ _ scalePositive]
  exact reflection.toLinearIsometry.angle_map u v

theorem inversion_sphere_away_from_origin {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    {x y : V} (nonzero : x ≠ 0) (offCenter : ‖y‖ ^ 2 - r ^ 2 ≠ 0) :
    x ∈ sphere y r ↔ inversion (0 : V) R x ∈
      sphere ((R ^ 2 / (‖y‖ ^ 2 - r ^ 2)) • y) (R ^ 2 * r / |‖y‖ ^ 2 - r ^ 2|) := by
  let k := ‖y‖ ^ 2 - r ^ 2
  let scale := (R / ‖x‖) ^ 2
  let factor := R ^ 2 / k
  let radius := R ^ 2 * r / |k|
  have nonzeroNorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr nonzero
  have radiusNonneg : 0 ≤ radius := div_nonneg (mul_nonneg (sq_nonneg R) hr) (abs_nonneg _)
  have formula : inversion (0 : V) R x = scale • x := by simp [inversion, scale, dist_eq_norm]
  have expansion :
      ‖scale • x - factor • y‖ ^ 2 - radius ^ 2 =
        (R ^ 4 / (k * ‖x‖ ^ 2)) * (‖x - y‖ ^ 2 - r ^ 2) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow]
    simp only [Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, scale, factor, radius, k, div_pow, sq_abs]
    field_simp [nonzeroNorm, offCenter]
    ring
  have factorNonzero : R ^ 4 / (k * ‖x‖ ^ 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hR.ne') (mul_ne_zero offCenter (pow_ne_zero _ nonzeroNorm))
  change x ∈ sphere y r ↔ inversion (0 : V) R x ∈ sphere (factor • y) radius
  rw [formula, mem_sphere, mem_sphere, dist_eq_norm, dist_eq_norm,
    ← sq_eq_sq₀ (norm_nonneg _) hr, ← sq_eq_sq₀ (norm_nonneg _) radiusNonneg,
    ← sub_eq_zero (a := ‖x - y‖ ^ 2) (b := r ^ 2),
    ← sub_eq_zero (a := ‖scale • x - factor • y‖ ^ 2) (b := radius ^ 2), expansion, mul_eq_zero]
  simp only [factorNonzero, false_or]

end MathTraverse.CircleInversion
