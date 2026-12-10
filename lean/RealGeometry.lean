module

public import Mathlib.Analysis.Real.Sqrt
public import CoordinateGeometry

@[expose] public section

namespace MathTraverse.CoordinateGeometry

noncomputable def distance (p q : Point ℝ) : ℝ := Real.sqrt (distanceSquared p q)

theorem distance_nonneg (p q : Point ℝ) : 0 ≤ distance p q := Real.sqrt_nonneg _

theorem distance_sq (p q : Point ℝ) : distance p q ^ 2 = distanceSquared p q := by
  apply Real.sq_sqrt
  unfold distanceSquared
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem distance_comm (p q : Point ℝ) : distance p q = distance q p := by
  unfold distance
  rw [distanceSquared_comm]

theorem distance_eq_zero (p q : Point ℝ) : distance p q = 0 ↔ p = q := by
  constructor
  · intro h
    have he := distance_sq p q
    rw [h, zero_pow (by decide : 2 ≠ 0)] at he
    exact (distanceSquared_eq_zero_iff p q).mp he.symm
  · rintro rfl
    unfold distance distanceSquared
    simp

theorem distance_pos {p q : Point ℝ} (h : p ≠ q) : 0 < distance p q :=
  lt_of_le_of_ne (distance_nonneg p q) (Ne.symm (fun he => h ((distance_eq_zero p q).mp he)))

theorem distance_triangle (p q r : Point ℝ) : distance p r ≤ distance p q + distance q r :=
  triangle_inequality p q r (distance p q) (distance q r) (distance p r)
    (distance_nonneg p q) (distance_nonneg q r) (distance_sq p q) (distance_sq q r) (distance_sq p r)

theorem distance_along_line (p q : Point ℝ) (s t : ℝ) :
    distance (along p q s) (along p q t) = |t - s| * distance p q := by
  unfold distance
  rw [distanceSquared_along_line, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem vertical_displacement_le_distance (p q : Point ℝ) :
    |q.y - p.y| ≤ distance p q := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  unfold distanceSquared
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem distance_le_coordinate_steps (p q : Point ℝ) :
    distance p q ≤ |q.x - p.x| + |q.y - p.y| := by
  let corner : Point ℝ := ⟨q.x, p.y⟩
  have horizontal : distance p corner = |q.x - p.x| := by
    simp [distance, distanceSquared, corner, Real.sqrt_sq_eq_abs]
  have vertical : distance corner q = |q.y - p.y| := by
    simp [distance, distanceSquared, corner, Real.sqrt_sq_eq_abs]
  simpa only [horizontal, vertical] using distance_triangle p corner q

end MathTraverse.CoordinateGeometry
