module

public import ModelAngles

@[expose] public section
namespace MathTraverse.CoordinateGeometry

private theorem linear_of_additive_nonnegative (f : ℝ → ℝ)
    (nonnegative : ∀ x ≥ 0, 0 ≤ f x)
    (additive : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) {x : ℝ} (hx : 0 ≤ x) :
    f x = x * f 1 := by
  have zero : f 0 = 0 := by
    have both := additive 0 0 le_rfl le_rfl
    rw [zero_add] at both
    linarith
  have scale_nat (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : f ((n : ℝ) * y) = (n : ℝ) * f y := by
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, additive _ _ (by positivity) hy, ih, add_mul, one_mul]
  have nat_value (n : ℕ) : f (n : ℝ) = (n : ℝ) * f 1 := by
    simpa only [mul_one] using scale_nat n zero_le_one
  have rat_value (q : ℚ) (hq : (0 : ℝ) ≤ q) : f (q : ℝ) = (q : ℝ) * f 1 := by
    have denPositive : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
    have ratio : (q.num : ℝ) / (q.den : ℝ) = (q : ℝ) := (Rat.cast_def q).symm
    have numerator : 0 ≤ q.num := by
      rw [← ratio] at hq
      have signed := (le_div_iff₀ denPositive).mp hq
      rw [zero_mul] at signed
      exact_mod_cast signed
    have scaled : (q.den : ℝ) * (q : ℝ) = (q.num.toNat : ℝ) := by
      rw [← ratio, mul_div_cancel₀ _ denPositive.ne', ← Int.cast_natCast, Int.toNat_of_nonneg numerator]
    have property := scale_nat q.den hq
    rw [scaled, nat_value] at property
    apply mul_left_cancel₀ denPositive.ne'
    rw [← property, ← mul_assoc, scaled]
  have monotone {y z : ℝ} (hy : 0 ≤ y) (le : y ≤ z) : f y ≤ f z := by
    have h := additive y (z - y) hy (sub_nonneg.mpr le)
    rw [show y + (z - y) = z by ring] at h
    linarith [nonnegative (z - y) (sub_nonneg.mpr le)]
  rcases (nonnegative 1 zero_le_one).eq_or_lt with hzero | pos
  · rw [← hzero, mul_zero]
    obtain ⟨n, large⟩ := exists_nat_gt x
    have hle := monotone hx large.le
    rw [nat_value, ← hzero, mul_zero] at hle
    exact le_antisymm hle (nonnegative _ hx)
  · apply le_antisymm
    · by_contra! bigger
      obtain ⟨q, lo, hi⟩ := exists_rat_btwn ((lt_div_iff₀ pos).mpr bigger)
      have qnonnegative : (0 : ℝ) ≤ q := hx.trans lo.le
      have order := monotone hx lo.le
      rw [rat_value q qnonnegative] at order
      exact (not_lt_of_ge order) ((lt_div_iff₀ pos).mp hi)
    · by_contra! smaller
      obtain ⟨q, lo, hi⟩ := exists_rat_btwn ((div_lt_iff₀ pos).mpr smaller)
      have qnonnegative : (0 : ℝ) ≤ q := (div_nonneg (nonnegative _ hx) pos.le).trans lo.le
      have order := monotone qnonnegative hi.le
      rw [rat_value q qnonnegative] at order
      exact (not_lt_of_ge order) ((div_lt_iff₀ pos).mp lo)

theorem rectangle_area_formula (area : ℝ → ℝ → ℝ)
    (nonnegative : ∀ a b, 0 ≤ a → 0 ≤ b → 0 ≤ area a b) (unit : area 1 1 = 1)
    (split_width : ∀ a b h, 0 ≤ a → 0 ≤ b → 0 ≤ h → area (a + b) h = area a h + area b h)
    (split_height : ∀ w a b, 0 ≤ w → 0 ≤ a → 0 ≤ b → area w (a + b) = area w a + area w b)
    {w h : ℝ} (width : 0 ≤ w) (height : 0 ≤ h) : area w h = w * h := by
  have horizontal := linear_of_additive_nonnegative (fun w => area w h)
    (fun w hw => nonnegative w h hw height) (fun a b ha hb => split_width a b h ha hb height) width
  have vertical := linear_of_additive_nonnegative (area 1) (nonnegative 1 · zero_le_one ·)
    (split_height 1 · · zero_le_one · ·) height
  change area w h = w * area 1 h at horizontal
  rw [unit, mul_one] at vertical
  rwa [vertical] at horizontal

noncomputable def triangleArea (a b p : Point ℝ) : ℝ := |determinantAt a b p| / 2

theorem triangleArea_cyclic (a b p : Point ℝ) : triangleArea a b p = triangleArea b p a := by
  unfold triangleArea
  rw [show determinantAt a b p = determinantAt b p a by unfold determinantAt; ring]

theorem triangleArea_swap (a b p : Point ℝ) : triangleArea a b p = triangleArea a p b := by
  unfold triangleArea
  rw [show determinantAt a b p = -determinantAt a p b by unfold determinantAt; ring, abs_neg]

theorem triangleArea_base_height (a b p : Point ℝ) {t : ℝ}
    (perpendicular : dotAt (along a b t) p (along a b (t + 1)) = 0) :
    triangleArea a b p = distance a b * distance (along a b t) p / 2 := by
  let foot := along a b t
  have square : distanceSquared a b * distanceSquared foot p =
      dotAt foot p (along a b (t + 1)) ^ 2 + determinantAt a b p ^ 2 := by
    unfold distanceSquared dotAt determinantAt foot along
    ring
  rw [perpendicular, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, ← distance_sq, ← distance_sq, ← mul_pow] at square
  have lengths := congrArg Real.sqrt square
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (mul_nonneg (distance_nonneg a b) (distance_nonneg foot p))] at lengths
  unfold triangleArea
  rw [← lengths]

theorem triangleArea_right (a b p : Point ℝ) (right : dotAt a p b = 0) :
    triangleArea a b p = distance a b * distance a p / 2 := by
  have ends : along a b 0 = a ∧ along a b (0 + 1) = b := by
    cases a
    cases b
    simp [along]
  have h := triangleArea_base_height a b p (t := 0)
  rw [ends.1, ends.2] at h
  exact h right

theorem triangleArea_split_base (a b p : Point ℝ) {t : ℝ} (inside : t ∈ Set.Icc (0 : ℝ) 1) :
    triangleArea a (along a b t) p + triangleArea (along a b t) b p = triangleArea a b p := by
  have first : determinantAt a (along a b t) p = t * determinantAt a b p := by
    unfold determinantAt along
    ring
  have last : determinantAt (along a b t) b p = (1 - t) * determinantAt a b p := by
    unfold determinantAt along
    ring
  rw [triangleArea, triangleArea, triangleArea, first, last, abs_mul, abs_mul, abs_of_nonneg inside.1,
    abs_of_nonneg (sub_nonneg.mpr inside.2)]
  ring

theorem triangleArea_dilate (o a b p : Point ℝ) (k : ℝ) :
    triangleArea (along o a k) (along o b k) (along o p k) = k ^ 2 * triangleArea a b p := by
  have scale : determinantAt (along o a k) (along o b k) (along o p k) = k ^ 2 * determinantAt a b p := by
    unfold determinantAt along
    ring
  simp only [triangleArea, scale, abs_mul, abs_of_nonneg (sq_nonneg k)]
  ring

private theorem distance_parallel_side (a b d : Point ℝ) {k : ℝ} (nonnegative : 0 ≤ k) :
    distance d (⟨d.x + k * (b.x - a.x), d.y + k * (b.y - a.y)⟩ : Point ℝ) = k * distance a b := by
  let c : Point ℝ := ⟨d.x + k * (b.x - a.x), d.y + k * (b.y - a.y)⟩
  have square : distanceSquared d c = k ^ 2 * distanceSquared a b := by
    unfold distanceSquared c
    ring
  rw [← distance_sq, ← distance_sq, ← mul_pow] at square
  have h := congrArg Real.sqrt square
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (distance_nonneg d c),
    abs_of_nonneg (mul_nonneg nonnegative (distance_nonneg a b))] at h
  exact h

theorem trapezoid_area (a b d : Point ℝ) {t k : ℝ} (nonnegative : 0 ≤ k)
    (perpendicular : dotAt (along a b t) d (along a b (t + 1)) = 0) :
    let c : Point ℝ := ⟨d.x + k * (b.x - a.x), d.y + k * (b.y - a.y)⟩
    triangleArea a b d + triangleArea b c d =
      (distance a b + distance d c) * distance (along a b t) d / 2 := by
  intro c
  have det : determinantAt b c d = k * determinantAt a b d := by
    unfold determinantAt c
    ring
  have top : triangleArea b c d = k * triangleArea a b d := by
    simp only [triangleArea, det, abs_mul, abs_of_nonneg nonnegative]
    ring
  rw [top, distance_parallel_side a b d nonnegative, triangleArea_base_height a b d perpendicular]
  ring

theorem parallelogram_area (a b d : Point ℝ) {t : ℝ}
    (perpendicular : dotAt (along a b t) d (along a b (t + 1)) = 0) :
    let c : Point ℝ := ⟨d.x + (b.x - a.x), d.y + (b.y - a.y)⟩
    triangleArea a b d + triangleArea b c d = distance a b * distance (along a b t) d := by
  have equal := trapezoid_area a b d (k := 1) zero_le_one perpendicular
  dsimp only at equal ⊢
  rw [distance_parallel_side a b d zero_le_one] at equal
  simp only [one_mul] at equal
  convert equal using 1
  ring

end MathTraverse.CoordinateGeometry
