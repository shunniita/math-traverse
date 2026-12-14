module

public import RealGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace MathTraverse.CoordinateGeometry

private theorem eq_of_nonnegative_same_square {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (equal : u ^ 2 = v ^ 2) : u = v := by
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hu, abs_of_nonneg hv] using congrArg Real.sqrt equal

theorem parabola_focus_directrix (p : Point ℝ) (focal : ℝ) :
    distance (⟨0, focal⟩ : Point ℝ) p = |p.y + focal| ↔ p.x ^ 2 = 4 * focal * p.y := by
  have squared : distance (⟨0, focal⟩ : Point ℝ) p ^ 2 = p.x ^ 2 + (p.y - focal) ^ 2 := by
    rw [distance_sq]
    simp [distanceSquared]
  constructor
  · intro equal
    rw [equal, sq_abs] at squared
    linear_combination -squared
  · intro equation
    apply eq_of_nonnegative_same_square (distance_nonneg _ _) (abs_nonneg _)
    rw [squared, sq_abs]
    linear_combination equation

private noncomputable def focusDistance (x : ℝ) (p : Point ℝ) : ℝ := distance ⟨x, 0⟩ p

private theorem focal_distance_sq (x : ℝ) (p : Point ℝ) : focusDistance x p ^ 2 = (p.x - x) ^ 2 + p.y ^ 2 := by
  rw [focusDistance, distance_sq]
  simp [distanceSquared]

private theorem focal_square_left (p : Point ℝ) (a c : ℝ) :
    (a * focusDistance (-c) p) ^ 2 - (a ^ 2 + c * p.x) ^ 2 =
      (a ^ 2 - c ^ 2) * p.x ^ 2 + a ^ 2 * p.y ^ 2 - a ^ 2 * (a ^ 2 - c ^ 2) := by
  rw [mul_pow, focal_distance_sq]
  ring

private theorem focal_square_right (p : Point ℝ) (a c : ℝ) :
    (a * focusDistance c p) ^ 2 - (a ^ 2 - c * p.x) ^ 2 =
      (a ^ 2 - c ^ 2) * p.x ^ 2 + a ^ 2 * p.y ^ 2 - a ^ 2 * (a ^ 2 - c ^ 2) := by
  rw [mul_pow, focal_distance_sq]
  ring

private theorem focal_sum_mul_difference (p : Point ℝ) (c : ℝ) :
    (focusDistance (-c) p + focusDistance c p) * (focusDistance (-c) p - focusDistance c p) =
      4 * c * p.x := by
  calc
    _ = focusDistance (-c) p ^ 2 - focusDistance c p ^ 2 := by ring
    _ = _ := by rw [focal_distance_sq, focal_distance_sq]; ring

private theorem normalized_conic_equation (p : Point ℝ) {a c : ℝ} (ha : a ≠ 0) (diff : a ^ 2 - c ^ 2 ≠ 0) :
    (p.x ^ 2 / a ^ 2 + p.y ^ 2 / (a ^ 2 - c ^ 2) = 1) ↔
      (a ^ 2 - c ^ 2) * p.x ^ 2 + a ^ 2 * p.y ^ 2 = a ^ 2 * (a ^ 2 - c ^ 2) := by
  constructor
  · intro equation
    field_simp [ha, diff] at equation
    linear_combination equation
  · intro equation
    field_simp [ha, diff]
    linear_combination equation

private theorem absolute_focal_forms (p : Point ℝ) {a c : ℝ} (ha : 0 < a)
    (equation : (a ^ 2 - c ^ 2) * p.x ^ 2 + a ^ 2 * p.y ^ 2 = a ^ 2 * (a ^ 2 - c ^ 2)) :
    a * focusDistance (-c) p = |a ^ 2 + c * p.x| ∧ a * focusDistance c p = |a ^ 2 - c * p.x| := by
  have nonneg (f : ℝ) : 0 ≤ a * focusDistance f p := mul_nonneg ha.le (distance_nonneg _ _)
  have left := focal_square_left p a c
  have right := focal_square_right p a c
  rw [equation, sub_self] at left right
  exact ⟨eq_of_nonnegative_same_square (nonneg _) (abs_nonneg _) (by rwa [sq_abs, ← sub_eq_zero]),
    eq_of_nonnegative_same_square (nonneg _) (abs_nonneg _) (by rwa [sq_abs, ← sub_eq_zero])⟩

theorem ellipse_focus_sum (p : Point ℝ) {a c : ℝ} (nonnegative : 0 ≤ c) (ordered : c < a) :
    distance (⟨-c, 0⟩ : Point ℝ) p + distance (⟨c, 0⟩ : Point ℝ) p = 2 * a ↔
      p.x ^ 2 / a ^ 2 + p.y ^ 2 / (a ^ 2 - c ^ 2) = 1 := by
  have ha := nonnegative.trans_lt ordered
  have diff : 0 < a ^ 2 - c ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) ordered)
  change focusDistance (-c) p + focusDistance c p = 2 * a ↔ _
  rw [normalized_conic_equation p ha.ne' diff.ne']
  constructor
  · intro sum
    have product := focal_sum_mul_difference p c
    rw [sum] at product
    have left : a * focusDistance (-c) p = a ^ 2 + c * p.x := by linear_combination (product + 2 * a * sum) / 4
    have equation := focal_square_left p a c
    rw [left, sub_self] at equation
    exact sub_eq_zero.mp equation.symm
  · intro equation
    obtain ⟨left, right⟩ := absolute_focal_forms p ha equation
    have square : p.x ^ 2 ≤ a ^ 2 := by
      apply (mul_le_mul_iff_of_pos_left diff).mp
      nlinarith only [equation, mul_nonneg (sq_nonneg a) (sq_nonneg p.y)]
    have bounded : -a ≤ p.x ∧ p.x ≤ a := abs_le.mp (by simpa only [abs_of_pos ha] using sq_le_sq.mp square)
    have upper : c * p.x ≤ a ^ 2 := (mul_le_mul_of_nonneg_left bounded.2 nonnegative).trans
      (by simpa only [pow_two] using mul_le_mul_of_nonneg_right ordered.le ha.le)
    have lower : -a ^ 2 ≤ c * p.x := by
      have first := mul_le_mul_of_nonneg_left bounded.1 nonnegative
      have second := mul_le_mul_of_nonneg_right ordered.le ha.le
      nlinarith only [first, second]
    rw [abs_of_nonneg (by linarith only [lower])] at left
    rw [abs_of_nonneg (sub_nonneg.mpr upper)] at right
    apply mul_left_cancel₀ ha.ne'
    linear_combination left + right

theorem hyperbola_focus_difference (p : Point ℝ) {a c : ℝ} (ha : 0 < a) (ordered : a < c) :
    |distance (⟨-c, 0⟩ : Point ℝ) p - distance (⟨c, 0⟩ : Point ℝ) p| = 2 * a ↔
      p.x ^ 2 / a ^ 2 - p.y ^ 2 / (c ^ 2 - a ^ 2) = 1 := by
  have cPositive := ha.trans ordered
  have diff : 0 < c ^ 2 - a ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) ordered)
  have denominator : a ^ 2 - c ^ 2 = -(c ^ 2 - a ^ 2) := by ring
  have normalized := normalized_conic_equation p ha.ne' (ne_of_lt (by linarith only [diff] :
    a ^ 2 - c ^ 2 < 0))
  rw [← (by simpa only [denominator, div_neg, sub_eq_add_neg] using normalized.symm :
    (a ^ 2 - c ^ 2) * p.x ^ 2 + a ^ 2 * p.y ^ 2 = a ^ 2 * (a ^ 2 - c ^ 2) ↔
      p.x ^ 2 / a ^ 2 - p.y ^ 2 / (c ^ 2 - a ^ 2) = 1)]
  change |focusDistance (-c) p - focusDistance c p| = 2 * a ↔ _
  constructor
  · intro difference
    have product := focal_sum_mul_difference p c
    have focal := focal_square_left p a c
    rcases le_total (focusDistance c p) (focusDistance (-c) p) with branch | branch
    · rw [abs_of_nonneg (sub_nonneg.mpr branch)] at difference
      rw [difference] at product
      have left : a * focusDistance (-c) p = a ^ 2 + c * p.x := by
        linear_combination (product + 2 * a * difference) / 4
      rw [left, sub_self] at focal
      exact sub_eq_zero.mp focal.symm
    · rw [abs_of_nonpos (sub_nonpos.mpr branch)] at difference
      have signedDifference : focusDistance (-c) p - focusDistance c p = -(2 * a) := by linarith
      rw [signedDifference] at product
      have left : a * focusDistance (-c) p = -(a ^ 2 + c * p.x) := by
        linear_combination (-product + 2 * a * signedDifference) / 4
      rw [left, neg_sq, sub_self] at focal
      exact sub_eq_zero.mp focal.symm
  · intro equation
    obtain ⟨left, right⟩ := absolute_focal_forms p ha equation
    have square : a ^ 2 ≤ p.x ^ 2 := by
      apply (mul_le_mul_iff_of_pos_left diff).mp
      nlinarith only [equation, mul_nonneg (sq_nonneg a) (sq_nonneg p.y)]
    have magnitude : a ≤ |p.x| := by simpa only [abs_of_pos ha] using sq_le_sq.mp square
    have lower : a ^ 2 ≤ c * |p.x| := calc
      a ^ 2 ≤ c * a := by simpa only [pow_two] using mul_le_mul_of_nonneg_right ordered.le ha.le
      _ ≤ c * |p.x| := mul_le_mul_of_nonneg_left magnitude cPositive.le
    apply mul_left_cancel₀ ha.ne'
    have scaled : |a * (focusDistance (-c) p - focusDistance c p)| =
        a * |focusDistance (-c) p - focusDistance c p| := by rw [abs_mul, abs_of_pos ha]
    rw [← scaled, mul_sub, left, right]
    rcases le_total 0 p.x with branch | branch
    · rw [abs_of_nonneg branch] at lower
      have leftSign : 0 ≤ a ^ 2 + c * p.x := by linarith only [lower, sq_nonneg a]
      have rightSign : a ^ 2 - c * p.x ≤ 0 := by linarith only [lower]
      rw [abs_of_nonneg leftSign, abs_of_nonpos rightSign]
      have differenceSign : 0 ≤ a ^ 2 + c * p.x - -(a ^ 2 - c * p.x) := by
        linarith only [sq_nonneg a]
      rw [abs_of_nonneg differenceSign]
      ring
    · rw [abs_of_nonpos branch] at lower
      have leftSign : a ^ 2 + c * p.x ≤ 0 := by linarith only [lower]
      have rightSign : 0 ≤ a ^ 2 - c * p.x := by linarith only [lower, sq_nonneg a]
      rw [abs_of_nonpos leftSign, abs_of_nonneg rightSign]
      have differenceSign : -(a ^ 2 + c * p.x) - (a ^ 2 - c * p.x) ≤ 0 := by
        linarith only [sq_nonneg a]
      rw [abs_of_nonpos differenceSign]
      ring

theorem focus_directrix_eccentricity (p : Point ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (distinct : a ≠ c) :
    distance (⟨c, 0⟩ : Point ℝ) p = (c / a) * |p.x - a ^ 2 / c| ↔
      p.x ^ 2 / a ^ 2 + p.y ^ 2 / (a ^ 2 - c ^ 2) = 1 := by
  have diff : a ^ 2 - c ^ 2 ≠ 0 := by
    intro zero
    exact distinct (eq_of_nonnegative_same_square ha.le hc.le (sub_eq_zero.mp zero))
  change focusDistance c p = (c / a) * |p.x - a ^ 2 / c| ↔ _
  rw [normalized_conic_equation p ha.ne' diff]
  have scaled : a * ((c / a) * |p.x - a ^ 2 / c|) = |a ^ 2 - c * p.x| := calc
    _ = c * |p.x - a ^ 2 / c| := by field_simp [ha.ne']
    _ = |-(c * (p.x - a ^ 2 / c))| := by rw [abs_neg, abs_mul, abs_of_pos hc]
    _ = _ := by
      congr 1
      field_simp [hc.ne']
      ring
  constructor
  · intro relation
    have focal := focal_square_right p a c
    rw [relation, scaled, sq_abs, sub_self] at focal
    exact sub_eq_zero.mp focal.symm
  · intro equation
    apply mul_left_cancel₀ ha.ne'
    rw [scaled]
    exact (absolute_focal_forms p ha equation).2

theorem rotate_quadratic_form (a b c θ x y : ℝ) :
    a * (x * Real.cos θ - y * Real.sin θ) ^ 2 +
      b * (x * Real.cos θ - y * Real.sin θ) * (x * Real.sin θ + y * Real.cos θ) +
      c * (x * Real.sin θ + y * Real.cos θ) ^ 2 =
    (a * Real.cos θ ^ 2 + b * Real.sin θ * Real.cos θ + c * Real.sin θ ^ 2) * x ^ 2 +
      (b * Real.cos (2 * θ) - (a - c) * Real.sin (2 * θ)) * x * y +
      (a * Real.sin θ ^ 2 - b * Real.sin θ * Real.cos θ + c * Real.cos θ ^ 2) * y ^ 2 := by
  rw [two_mul θ, Real.cos_add, Real.sin_add]
  ring

theorem rotated_discriminant (a b c θ : ℝ) :
    (b * Real.cos (2 * θ) - (a - c) * Real.sin (2 * θ)) ^ 2 -
      4 * (a * Real.cos θ ^ 2 + b * Real.sin θ * Real.cos θ + c * Real.sin θ ^ 2) *
        (a * Real.sin θ ^ 2 - b * Real.sin θ * Real.cos θ + c * Real.cos θ ^ 2) = b ^ 2 - 4 * a * c := by
  rw [two_mul θ, Real.cos_add, Real.sin_add]
  calc
    _ = (b ^ 2 - 4 * a * c) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2 := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_pow, mul_one]

theorem exists_rotation_removing_mixed_term (a b c : ℝ) :
    ∃ θ : ℝ, b * Real.cos (2 * θ) = (a - c) * Real.sin (2 * θ) := by
  by_cases same : a = c
  · refine ⟨Real.pi / 4, ?_⟩
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, same, sub_self, mul_zero, zero_mul]
  · let t := b / (a - c)
    refine ⟨Real.arctan t / 2, ?_⟩
    rw [show 2 * (Real.arctan t / 2) = Real.arctan t by ring, Real.cos_arctan, Real.sin_arctan]
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one]
    congr 1
    dsimp only [t]
    field_simp [sub_ne_zero.mpr same]

end MathTraverse.CoordinateGeometry
