module

public import RealGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathTraverse.CoordinateGeometry

noncomputable def modelAngle (a o b : Point ℝ) : ℝ :=
  Real.arccos (dotAt o a b / (distance o a * distance o b))

theorem abs_dot_le_distances (a o b : Point ℝ) : |dotAt o a b| ≤ distance o a * distance o b := by
  have h := cauchy_schwarz_squared (a.x - o.x) (a.y - o.y) (b.x - o.x) (b.y - o.y)
  change (dotAt o a b) ^ 2 ≤ distanceSquared o a * distanceSquared o b at h
  rw [← distance_sq o a, ← distance_sq o b, ← mul_pow] at h
  simpa only [abs_of_nonneg (mul_nonneg (distance_nonneg o a) (distance_nonneg o b))] using sq_le_sq.mp h

theorem cos_modelAngle {a o b : Point ℝ} (ha : o ≠ a) (hb : o ≠ b) :
    Real.cos (modelAngle a o b) = dotAt o a b / (distance o a * distance o b) := by
  have hp := mul_pos (distance_pos ha) (distance_pos hb)
  obtain ⟨lower, upper⟩ := abs_le.mp (abs_dot_le_distances a o b)
  apply Real.cos_arccos
  · exact (le_div_iff₀ hp).mpr (by simpa [neg_mul] using lower)
  · exact (div_le_one₀ hp).mpr upper

theorem cos_modelAngle_mul_legs {a o b : Point ℝ} (ha : o ≠ a) (hb : o ≠ b) :
    Real.cos (modelAngle a o b) * (distance o a * distance o b) = dotAt o a b := by
  rw [cos_modelAngle ha hb]
  exact div_mul_cancel₀ _ (mul_ne_zero (distance_pos ha).ne' (distance_pos hb).ne')

theorem model_angle_copy {a o : Point ℝ} (distinct : o ≠ a) {θ : ℝ} (positive : 0 < θ) (ltPi : θ < Real.pi)
    (side : ℝ) (sideUnit : side ^ 2 = 1) :
    ∃! b : Point ℝ, distance o b = distance o a ∧ modelAngle a o b = θ ∧ side * lineThrough o a b < 0 := by
  let x := a.x - o.x
  let y := a.y - o.y
  let b : Point ℝ := ⟨o.x + x * Real.cos θ - y * (side * Real.sin θ),
    o.y + x * (side * Real.sin θ) + y * Real.cos θ⟩
  have normPositive := distanceSquared_pos distinct
  have sameSquared : distanceSquared o b = distanceSquared o a := by
    calc
      _ = distanceSquared o a * (Real.sin θ ^ 2 * side ^ 2 + Real.cos θ ^ 2) := by
        dsimp [distanceSquared, b, x, y]
        ring
      _ = _ := by rw [sideUnit, mul_one, Real.sin_sq_add_cos_sq, mul_one]
  have length : distance o b = distance o a := by simp only [distance, sameSquared]
  have dot : dotAt o a b = Real.cos θ * distanceSquared o a := by
    dsimp [dotAt, distanceSquared, b, x, y]
    ring
  have angle : modelAngle a o b = θ := by
    unfold modelAngle
    rw [length, dot, ← distance_sq, pow_two, mul_div_assoc,
      div_self (mul_ne_zero (distance_pos distinct).ne' (distance_pos distinct).ne'), mul_one,
      Real.arccos_cos positive.le ltPi.le]
  have inHalfPlane : side * lineThrough o a b < 0 := by
    calc
      _ = -Real.sin θ * (side ^ 2 * distanceSquared o a) := by
        dsimp [lineThrough, distanceSquared, b, x, y]
        ring
      _ < 0 := by
        rw [sideUnit, one_mul]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi positive ltPi)) normPositive
  refine ⟨b, ⟨length, angle, inHalfPlane⟩, ?_⟩
  rintro p ⟨pLength, pAngle, pHalfPlane⟩
  have pSquared : distanceSquared o p = distanceSquared o a := by rw [← distance_sq, pLength, distance_sq]
  have oNeP : o ≠ p := by
    intro eq
    rw [← eq, ← distance_sq, (distance_eq_zero o o).mpr rfl, zero_pow (by decide)] at pSquared
    exact normPositive.ne' pSquared.symm
  have pDot : dotAt o a p = dotAt o a b := by
    rw [← cos_modelAngle_mul_legs distinct oNeP, pAngle, pLength, dot, ← distance_sq, pow_two]
  have energy (q : Point ℝ) : dotAt o a q ^ 2 + lineThrough o a q ^ 2 = distanceSquared o a * distanceSquared o q := by
    simp only [dotAt, lineThrough, distanceSquared]
    ring
  have pLineSquared : lineThrough o a p ^ 2 = lineThrough o a b ^ 2 := by
    have pe := energy p
    have be := energy b
    rw [pSquared, pDot] at pe
    rw [sameSquared] at be
    linarith
  have pLine : lineThrough o a p = lineThrough o a b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp pLineSquared with eq | opposed
    · exact eq
    · rw [opposed, mul_neg] at pHalfPlane
      linarith
  have horizontal : p.x = b.x := by
    have coordinate : (p.x - b.x) * distanceSquared o a = 0 := by
      simp only [dotAt, lineThrough] at pDot pLine
      simp only [distanceSquared]
      linear_combination (a.x - o.x) * pDot + (a.y - o.y) * pLine
    exact sub_eq_zero.mp ((mul_eq_zero.mp coordinate).resolve_right normPositive.ne')
  have vertical : p.y = b.y := by
    have coordinate : (p.y - b.y) * distanceSquared o a = 0 := by
      simp only [dotAt, lineThrough] at pDot pLine
      simp only [distanceSquared]
      linear_combination (a.y - o.y) * pDot - (a.x - o.x) * pLine
    exact sub_eq_zero.mp ((mul_eq_zero.mp coordinate).resolve_right normPositive.ne')
  exact congrArg₂ Point.mk horizontal vertical

theorem modelAngle_eq_right_iff {a o b : Point ℝ} (ha : o ≠ a) (hb : o ≠ b) :
    modelAngle a o b = Real.pi / 2 ↔ dotAt o a b = 0 := by
  unfold modelAngle
  rw [Real.arccos_eq_pi_div_two]
  have hp := mul_pos (distance_pos ha) (distance_pos hb)
  exact div_eq_zero_iff
    |> fun h => h.trans ⟨fun h' => h'.resolve_right hp.ne', Or.inl⟩

theorem cosine_rule {a o b : Point ℝ} (ha : o ≠ a) (hb : o ≠ b) :
    distance a b ^ 2 = distance o a ^ 2 + distance o b ^ 2 -
      2 * distance o a * distance o b * Real.cos (modelAngle a o b) := by
  have hp := mul_pos (distance_pos ha) (distance_pos hb)
  have h := div_mul_cancel₀ (dotAt o a b) hp.ne'
  rw [← cos_modelAngle ha hb] at h
  rw [distance_sq a b, distance_sq o a, distance_sq o b, distanceSquared_sub_dot]
  nlinarith

theorem pythagoras_of_modelAngle_right {a o b : Point ℝ} (ha : o ≠ a) (hb : o ≠ b)
    (right : modelAngle a o b = Real.pi / 2) :
    distance a b ^ 2 = distance o a ^ 2 + distance o b ^ 2 := by
  rw [cosine_rule ha hb, right, Real.cos_pi_div_two, mul_zero, sub_zero]

theorem opposite_rays_supplementary (a o p : Point ℝ) (t : ℝ) (ht : 0 < t) :
    modelAngle a o p + modelAngle p o (along o a (-t)) = Real.pi := by
  have zero : along o a 0 = o := by
    cases o
    simp [along]
  have length : distance o (along o a (-t)) = t * distance o a := by
    simpa only [zero, sub_zero, abs_neg, abs_of_nonneg ht.le] using distance_along_line o a 0 (-t)
  have dot : dotAt o p (along o a (-t)) = -t * dotAt o a p := by
    simp only [dotAt, along]
    ring
  have ratio :
      dotAt o p (along o a (-t)) / (distance o p * distance o (along o a (-t))) =
        -(dotAt o a p / (distance o a * distance o p)) := by
    rw [dot, length]
    calc
      _ = -(t * dotAt o a p / (t * (distance o a * distance o p))) := by
        rw [← neg_div]
        congr 1 <;> ring
      _ = _ := by rw [mul_div_mul_left _ _ ht.ne']
  simp only [modelAngle, ratio, Real.arccos_neg]
  ring

theorem modelAngle_eq_of_sides {a o b a' o' b' : Point ℝ}
    (legA : distance o a = distance o' a') (legB : distance o b = distance o' b')
    (opposite : distance a b = distance a' b') : modelAngle a o b = modelAngle a' o' b' := by
  have h := distanceSquared_sub_dot a o b
  have h' := distanceSquared_sub_dot a' o' b'
  rw [← distance_sq a b, ← distance_sq o a, ← distance_sq o b, legA, legB, opposite] at h
  rw [← distance_sq a' b', ← distance_sq o' a', ← distance_sq o' b'] at h'
  have dot : dotAt o a b = dotAt o' a' b' := by linarith
  simp only [modelAngle, dot, legA, legB]

theorem sas_congruence {a o b a' o' b' : Point ℝ} (ha : o ≠ a) (hb : o ≠ b)
    (ha' : o' ≠ a') (hb' : o' ≠ b')
    (legA : distance o a = distance o' a') (legB : distance o b = distance o' b')
    (included : modelAngle a o b = modelAngle a' o' b') :
    distance a b = distance a' b' ∧
      modelAngle o a b = modelAngle o' a' b' ∧ modelAngle o b a = modelAngle o' b' a' := by
  have h := cosine_rule ha hb
  rw [legA, legB, included, ← cosine_rule ha' hb'] at h
  have h' := congrArg Real.sqrt h
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (distance_nonneg a b), abs_of_nonneg (distance_nonneg a' b')] at h'
  have reverseA : distance a o = distance a' o' := by simpa only [distance_comm a o, distance_comm a' o'] using legA
  have reverseB : distance b o = distance b' o' := by simpa only [distance_comm b o, distance_comm b' o'] using legB
  have reverseOpposite : distance b a = distance b' a' := by
    simpa only [distance_comm b a, distance_comm b' a'] using h'
  exact ⟨h', modelAngle_eq_of_sides reverseA h' legB, modelAngle_eq_of_sides reverseB reverseOpposite legA⟩

def determinantAt (o a b : Point ℝ) : ℝ :=
  (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x)

theorem sin_modelAngle_mul_legs {a o b : Point ℝ} (ha : o ≠ a) (hb : o ≠ b) :
    Real.sin (modelAngle a o b) * (distance o a * distance o b) = |determinantAt o a b| := by
  let d := distance o a * distance o b
  have hd : 0 < d := mul_pos (distance_pos ha) (distance_pos hb)
  have hc : Real.cos (modelAngle a o b) * d = dotAt o a b := cos_modelAngle_mul_legs ha hb
  have algebra : d ^ 2 = dotAt o a b ^ 2 + determinantAt o a b ^ 2 := by
    dsimp only [d]
    rw [mul_pow, distance_sq, distance_sq]
    unfold distanceSquared dotAt determinantAt
    ring
  have scaled := congrArg (fun v => d ^ 2 * v) (Real.sin_sq_add_cos_sq (modelAngle a o b))
  have dotSquared := congrArg (fun v : ℝ => v ^ 2) hc
  rw [mul_pow] at dotSquared
  have square : (Real.sin (modelAngle a o b) * d) ^ 2 = determinantAt o a b ^ 2 := by
    rw [mul_pow]
    nlinarith
  have nonneg : 0 ≤ Real.sin (modelAngle a o b) := by
    unfold modelAngle
    exact Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have h := congrArg Real.sqrt square
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg nonneg hd.le)] at h
  exact h

theorem sine_rule_cross {a o b : Point ℝ} (ha : o ≠ a) (hb : o ≠ b) (hab : a ≠ b) :
    Real.sin (modelAngle a o b) * distance o b =
      Real.sin (modelAngle o a b) * distance a b := by
  have left := sin_modelAngle_mul_legs ha hb
  have right := sin_modelAngle_mul_legs ha.symm hab
  have flip : determinantAt a o b = -determinantAt o a b := by unfold determinantAt; ring
  rw [flip, abs_neg, distance_comm a o] at right
  apply mul_left_cancel₀ (distance_pos ha).ne'
  calc
    _ = Real.sin (modelAngle a o b) * (distance o a * distance o b) := by ring
    _ = |determinantAt o a b| := left
    _ = Real.sin (modelAngle o a b) * (distance o a * distance a b) := right.symm
    _ = _ := by ring

theorem angle_bisector_side_ratio {a o b : Point ℝ} {t : ℝ}
    (ha : o ≠ a) (hb : o ≠ b) (noncollinear : determinantAt o a b ≠ 0)
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (bisects : modelAngle a o (along a b t) = modelAngle (along a b t) o b) :
    distance a (along a b t) / distance (along a b t) b = distance o a / distance o b := by
  let d := along a b t
  have left_det : determinantAt o a d = t * determinantAt o a b := by
    simp only [d, determinantAt, along]
    ring
  have right_det : determinantAt o d b = (1 - t) * determinantAt o a b := by
    simp only [d, determinantAt, along]
    ring
  have hd : o ≠ d := by
    intro he
    have zero : determinantAt o a d = 0 := by
      rw [← he]
      simp [determinantAt]
    rw [left_det] at zero
    exact (mul_ne_zero ht₀.ne' noncollinear) zero
  have hab : a ≠ b := by
    rintro rfl
    apply noncollinear
    unfold determinantAt
    ring
  have left := sin_modelAngle_mul_legs ha hd
  have right := sin_modelAngle_mul_legs hd hb
  rw [left_det, abs_mul, abs_of_pos ht₀, bisects] at left
  rw [right_det, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht₁.le)] at right
  have cross : t * distance o b = (1 - t) * distance o a := by
    apply mul_right_cancel₀ (abs_ne_zero.mpr noncollinear)
    calc
      _ = (t * |determinantAt o a b|) * distance o b := by ring
      _ = ((1 - t) * |determinantAt o a b|) * distance o a := by
        rw [← left, ← right]
        ring
      _ = _ := by ring
  have start : along a b 0 = a := by cases a; simp [along]
  have finish : along a b 1 = b := by cases b; simp [along]
  have ad : distance a d = t * distance a b := by
    simpa only [start, sub_zero, abs_of_pos ht₀] using distance_along_line a b 0 t
  have db : distance d b = (1 - t) * distance a b := by
    simpa only [finish, abs_of_pos (sub_pos.mpr ht₁)] using distance_along_line a b t 1
  rw [ad, db, mul_div_mul_right _ _ (distance_pos hab).ne']
  rw [mul_comm (1 - t)] at cross
  exact (div_eq_div_iff (sub_pos.mpr ht₁).ne' (distance_pos hb).ne').mpr cross

theorem triangle_area_sine_formula {a o b : Point ℝ} (ha : o ≠ a) (hb : o ≠ b) :
    |determinantAt o a b| / 2 = distance o a * distance o b * Real.sin (modelAngle a o b) / 2 := by
  rw [← sin_modelAngle_mul_legs ha hb]
  ring

end MathTraverse.CoordinateGeometry
