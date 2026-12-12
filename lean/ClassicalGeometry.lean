module

public import CoordinateGeometry
public import Mathlib.Geometry.Euclidean.NinePointCircle
public import Mathlib.Geometry.Euclidean.Sphere.Ptolemy
public import Mathlib.Geometry.Euclidean.Triangle

@[expose] public section
namespace MathTraverse.ClassicalGeometry

open EuclideanGeometry
open scoped EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

theorem secant_product_is_absolute_power {s : Sphere P} {a b p : P} (line : p ∈ line[ℝ, a, b])
    (left : a ∈ s) (right : b ∈ s) :
    dist p a * dist p b = |dist p s.center ^ 2 - s.radius ^ 2| :=
  Sphere.mul_dist_eq_abs_power line left right

theorem tangent_and_secant_power {s : Sphere P} {a b t p : P} (left : a ∈ s) (right : b ∈ s)
    (secant : p ∈ line[ℝ, a, b]) (tangent : s.IsTangentAt t (line[ℝ, p, t])) :
    dist p t ^ 2 = dist p a * dist p b := Sphere.dist_sq_eq_mul_dist_of_tangent_and_secant left right secant tangent

include V in
theorem ptolemy_inequality (a b c d : P) :
    dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist b c := by
  simpa only [mul_comm (dist b c) (dist a d)] using mul_dist_le_mul_dist_add_mul_dist a b c d

theorem ptolemy_of_cyclic_quadrilateral {a b c d p : P} (cyclic : Cospherical ({a, b, c, d} : Set P))
    (firstDiagonal : ∠ a p c = Real.pi) (secondDiagonal : ∠ b p d = Real.pi) :
    dist a c * dist b d = dist a b * dist c d + dist a d * dist b c := by
  have ptolemy := (mul_dist_add_mul_dist_eq_mul_dist_of_cospherical cyclic firstDiagonal secondDiagonal).symm
  simpa only [dist_comm d a, mul_comm (dist b c) (dist a d)] using ptolemy

theorem nine_point_circle_contains_points (t : Affine.Triangle ℝ P) (i : Fin 3) :
    t.faceOppositeCentroid i ∈ t.ninePointCircle ∧ t.altitudeFoot i ∈ t.ninePointCircle ∧
      midpoint ℝ t.orthocenter (t.points i) ∈ t.ninePointCircle := by
  refine ⟨t.faceOppositeCentroid_mem_ninePointCircle i, t.altitudeFoot_mem_ninePointCircle i, ?_⟩
  rw [← t.eulerPoint_eq_midpoint]
  exact t.eulerPoint_mem_ninePointCircle i

theorem nine_point_circle_center_and_radius (t : Affine.Triangle ℝ P) :
    t.ninePointCircle.center = midpoint ℝ t.circumcenter t.orthocenter ∧
      t.ninePointCircle.radius = t.circumradius / 2 := by
  refine ⟨?_, t.ninePointCircle_radius⟩
  apply vsub_left_cancel (p := t.circumcenter)
  rw [t.ninePointCircle_center, vadd_vsub, midpoint_vsub_left, t.orthocenter_eq_smul_vsub_vadd_circumcenter,
    vadd_vsub, smul_smul]
  norm_num [Affine.Simplex.centroid]

theorem euler_line_positions (t : Affine.Triangle ℝ P) :
    t.centroid -ᵥ t.circumcenter = (1 / 3 : ℝ) • (t.orthocenter -ᵥ t.circumcenter) ∧
    t.ninePointCircle.center -ᵥ t.circumcenter = (1 / 2 : ℝ) • (t.orthocenter -ᵥ t.circumcenter) := by
  constructor
  · rw [t.orthocenter_eq_smul_vsub_vadd_circumcenter, vadd_vsub, smul_smul]
    norm_num [Affine.Simplex.centroid]
  · rw [(nine_point_circle_center_and_radius t).1, midpoint_vsub_left]
    norm_num

theorem stewart (a b c p : P) (between : ∠ b p c = Real.pi) :
    dist a c ^ 2 * dist b p + dist a b ^ 2 * dist p c =
      dist b c * (dist a p ^ 2 + dist b p * dist p c) := by
  simpa only [dist_comm p c, add_comm (dist a b ^ 2 * dist c p)] using
    dist_sq_mul_dist_add_dist_sq_mul_dist a b c p between

include V in
theorem median_length (a b c : P) :
    dist a b ^ 2 + dist a c ^ 2 = 2 * (dist a (midpoint ℝ b c) ^ 2 + (dist b c / 2) ^ 2) :=
  dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq a b c

section Coordinates

open CoordinateGeometry

noncomputable def circlePower (center : Point ℝ) (radius : ℝ) (p : Point ℝ) : ℝ :=
  distanceSquared center p - radius ^ 2

private theorem power_difference_is_linear (a b : Point ℝ) (r s : ℝ) (p : Point ℝ) :
    circlePower a r p - circlePower b s p =
      lineValue (2 * (b.x - a.x)) (2 * (b.y - a.y))
        (a.x ^ 2 + a.y ^ 2 - r ^ 2 - (b.x ^ 2 + b.y ^ 2 - s ^ 2)) p := by
  simp only [circlePower, distanceSquared, lineValue]
  ring

theorem radical_center {a b c : Point ℝ} (noncollinear : lineThrough a b c ≠ 0) (r s t : ℝ) :
    ∃! p : Point ℝ, circlePower a r p = circlePower b s p ∧ circlePower a r p = circlePower c t p := by
  have determinant : 2 * (b.x - a.x) * (2 * (c.y - a.y)) -
      2 * (b.y - a.y) * (2 * (c.x - a.x)) ≠ 0 := by
    rw [show 2 * (b.x - a.x) * (2 * (c.y - a.y)) - 2 * (b.y - a.y) * (2 * (c.x - a.x)) =
      -4 * lineThrough a b c by simp only [lineThrough]; ring]
    exact mul_ne_zero (by norm_num) noncollinear
  obtain ⟨p, left, right, unique⟩ := line_intersection_exists_unique
    (2 * (b.x - a.x)) (2 * (b.y - a.y)) (a.x ^ 2 + a.y ^ 2 - r ^ 2 - (b.x ^ 2 + b.y ^ 2 - s ^ 2))
    (2 * (c.x - a.x)) (2 * (c.y - a.y)) (a.x ^ 2 + a.y ^ 2 - r ^ 2 - (c.x ^ 2 + c.y ^ 2 - t ^ 2))
    determinant
  refine ⟨p, ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩, ?_⟩
  · rwa [power_difference_is_linear]
  · rwa [power_difference_is_linear]
  · intro q hq
    apply unique q
    · rw [← power_difference_is_linear, hq.1, sub_self]
    · rw [← power_difference_is_linear, hq.2, sub_self]

noncomputable def projectionFoot (a b p : Point ℝ) : Point ℝ :=
  along a b (dotAt a p b / distanceSquared a b)

theorem projection_foot_is_perpendicular {a b p : Point ℝ} (distinct : a ≠ b) :
    dotAt (projectionFoot a b p) p (along a b (dotAt a p b / distanceSquared a b + 1)) = 0 := by
  rw [projectionFoot, foot_dot, div_mul_cancel₀ _ (distanceSquared_pos distinct).ne', sub_self]

theorem simson_line_normalized {u v x y : ℝ} (noncollinear : v ≠ 0) :
    let a : Point ℝ := ⟨0, 0⟩
    let b : Point ℝ := ⟨1, 0⟩
    let c : Point ℝ := ⟨u, v⟩
    let p : Point ℝ := ⟨x, y⟩
    let center : Point ℝ := ⟨1 / 2, (u ^ 2 + v ^ 2 - u) / (2 * v)⟩
    lineThrough (projectionFoot a b p) (projectionFoot b c p) (projectionFoot a c p) = 0 ↔
      distanceSquared center p = distanceSquared center a := by
  let leftNorm := u ^ 2 + v ^ 2
  let rightNorm := (u - 1) ^ 2 + v ^ 2
  have leftNonzero : leftNorm ≠ 0 := by dsimp [leftNorm]; positivity
  have rightNonzero : rightNorm ≠ 0 := by dsimp [rightNorm]; positivity
  let s := (x * u + y * v) / leftNorm
  let t := ((x - 1) * (u - 1) + y * v) / rightNorm
  let eqCircle := v * (x ^ 2 + y ^ 2 - x) + (u - u ^ 2 - v ^ 2) * y
  have scaleLeft : leftNorm * s = x * u + y * v := mul_div_cancel₀ _ leftNonzero
  have scaleRight : rightNorm * t = (x - 1) * (u - 1) + y * v := mul_div_cancel₀ _ rightNonzero
  have firstFoot : projectionFoot ⟨0, 0⟩ ⟨1, 0⟩ ⟨x, y⟩ = ⟨x, 0⟩ := by
    simp [projectionFoot, along, dotAt, distanceSquared]
  have secondFoot : projectionFoot ⟨1, 0⟩ ⟨u, v⟩ ⟨x, y⟩ = ⟨1 + t * (u - 1), t * v⟩ := by
    simp [projectionFoot, along, dotAt, distanceSquared, t, rightNorm]
  have thirdFoot : projectionFoot ⟨0, 0⟩ ⟨u, v⟩ ⟨x, y⟩ = ⟨s * u, s * v⟩ := by
    simp [projectionFoot, along, dotAt, distanceSquared, s, leftNorm]
  dsimp only
  rw [firstFoot, secondFoot, thirdFoot]
  have collinearity : (leftNorm * rightNorm) *
      lineThrough ⟨x, 0⟩ ⟨1 + t * (u - 1), t * v⟩ ⟨s * u, s * v⟩ = v ^ 2 * eqCircle := by
    calc
      _ = -v * (leftNorm * s * (1 - x) * rightNorm - leftNorm * s * (rightNorm * t) +
          x * (rightNorm * t) * leftNorm) := by
        simp only [lineThrough]
        ring
      _ = _ := by rw [scaleLeft, scaleRight]; dsimp [leftNorm, rightNorm, eqCircle]; ring
  let center : Point ℝ := ⟨1 / 2, (u ^ 2 + v ^ 2 - u) / (2 * v)⟩
  have circle : v * (distanceSquared center ⟨x, y⟩ - distanceSquared center ⟨0, 0⟩) = eqCircle := by
    dsimp [center, distanceSquared, eqCircle]
    field_simp [noncollinear]
    ring
  have scalingNonzero := mul_ne_zero leftNonzero rightNonzero
  have vsq := pow_ne_zero 2 noncollinear
  constructor
  · intro collinear
    rw [collinear, mul_zero, eq_comm] at collinearity
    have onCircle := (mul_eq_zero.mp collinearity).resolve_left vsq
    rw [onCircle] at circle
    exact sub_eq_zero.mp ((mul_eq_zero.mp circle).resolve_left noncollinear)
  · intro onCircle
    change distanceSquared center ⟨x, y⟩ = distanceSquared center ⟨0, 0⟩ at onCircle
    have zero : eqCircle = 0 := by rw [← circle, onCircle, sub_self, mul_zero]
    rw [zero, mul_zero] at collinearity
    exact (mul_eq_zero.mp collinearity).resolve_left scalingNonzero

end Coordinates

noncomputable def bisectorLengthSquared (a b c : ℝ) : ℝ := b * c * (1 - (a / (b + c)) ^ 2)

theorem bisector_length_squared_of_stewart {a b c m n length : ℝ}
    (side : 0 < a) (adjacent : 0 < b + c) (split : m + n = a) (ratio : b * m = c * n)
    (stewartEquation : b ^ 2 * m + c ^ 2 * n = a * (length ^ 2 + m * n)) :
    length ^ 2 = bisectorLengthSquared a b c := by
  have mValue : m = c * a / (b + c) := (eq_div_iff adjacent.ne').mpr (by linear_combination c * split + ratio)
  have nValue : n = b * a / (b + c) := (eq_div_iff adjacent.ne').mpr (by linear_combination b * split - ratio)
  have stewartLeft : b ^ 2 * m + c ^ 2 * n = a * (b * c) := by
    rw [mValue, nValue]
    field_simp [adjacent.ne']
  have product : m * n = b * c * (a / (b + c)) ^ 2 := by
    rw [mValue, nValue]
    ring
  rw [stewartLeft, product] at stewartEquation
  have normalized := mul_left_cancel₀ side.ne' stewartEquation
  simp only [bisectorLengthSquared]
  linear_combination -normalized

private theorem bisector_decreases_as_opposite_side_increases {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (larger : a < b) (triangle : b < a + c) :
    bisectorLengthSquared b a c < bisectorLengthSquared a b c := by
  have aRatio : 0 < a / (b + c) := div_pos ha (by positivity)
  have bRatio : 0 < b / (a + c) := div_pos hb (by positivity)
  have ratioOrder : a / (b + c) < b / (a + c) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_pos (sub_pos.mpr larger) (show 0 < a + b + c by positivity)]
  have bRatioSmall : b / (a + c) < 1 := (div_lt_one (by positivity)).mpr triangle
  have positive : 0 < 1 - (b / (a + c)) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr bRatioSmall) (show 0 < 1 + b / (a + c) by linarith)]
  have squareOrder : (a / (b + c)) ^ 2 ≤ (b / (a + c)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ratioOrder.le) (add_nonneg aRatio.le bRatio.le)]
  unfold bisectorLengthSquared
  calc
    _ < b * c * (1 - (b / (a + c)) ^ 2) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right larger hc) positive
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left squareOrder 1) (by positivity)

theorem steiner_lehmus_from_bisector_lengths {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (firstTriangle : a < b + c) (secondTriangle : b < a + c)
    (equal : bisectorLengthSquared a b c = bisectorLengthSquared b a c) : a = b := by
  rcases lt_trichotomy a b with less | equalSides | greater
  · exact ((bisector_decreases_as_opposite_side_increases ha hb hc less secondTriangle).ne equal.symm).elim
  · exact equalSides
  · exact ((bisector_decreases_as_opposite_side_increases hb ha hc greater firstTriangle).ne equal).elim

end MathTraverse.ClassicalGeometry
