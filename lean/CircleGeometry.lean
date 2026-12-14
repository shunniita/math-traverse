module

public import ModelAngles

@[expose] public section

namespace MathTraverse.CoordinateGeometry

theorem circle_line_intersection_parameter {a b o : Point ℝ} {r t s : ℝ} (hr : 0 ≤ r)
    (foot : dotAt (along a b t) o (along a b (t + 1)) = 0) :
    distance o (along a b s) = r ↔
      (s - t) ^ 2 * distanceSquared a b = r ^ 2 - distance o (along a b t) ^ 2 := by
  have square := distanceSquared_from_foot a b o t s foot
  rw [← distance_sq o (along a b s), ← distance_sq o (along a b t)] at square
  constructor
  · intro h
    rw [h] at square
    linarith
  · intro h
    have h' := congrArg Real.sqrt (show distance o (along a b s) ^ 2 = r ^ 2 by linarith)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (distance_nonneg _ _), abs_of_nonneg hr] at h'

theorem circle_line_no_intersection {a b o : Point ℝ} {r t : ℝ} (hr : 0 ≤ r)
    (foot : dotAt (along a b t) o (along a b (t + 1)) = 0)
    (outside : r < distance o (along a b t)) : ∀ s, distance o (along a b s) ≠ r := by
  intro s he
  have root := (circle_line_intersection_parameter hr foot).mp he
  have coeff : 0 ≤ distanceSquared a b := by rw [← distance_sq]; exact sq_nonneg _
  have bound := mul_nonneg (sq_nonneg (s - t)) coeff
  have h := mul_pos (sub_pos.mpr outside) (show 0 < distance o (along a b t) + r by linarith)
  nlinarith

theorem circle_line_one_intersection {a b o : Point ℝ} {r t : ℝ} (hab : a ≠ b)
    (foot : dotAt (along a b t) o (along a b (t + 1)) = 0)
    (tangent : distance o (along a b t) = r) (s : ℝ) :
    distance o (along a b s) = r ↔ s = t := by
  have hr : 0 ≤ r := tangent ▸ distance_nonneg _ _
  have coeff := distanceSquared_pos hab
  rw [circle_line_intersection_parameter hr foot, tangent, sub_self]
  simp [coeff.ne', sub_eq_zero]

theorem circle_line_two_intersections {a b o : Point ℝ} {r t : ℝ} (hab : a ≠ b)
    (foot : dotAt (along a b t) o (along a b (t + 1)) = 0)
    (inside : distance o (along a b t) < r) :
    ∃ offset > 0, ∀ s, distance o (along a b s) = r ↔ s = t - offset ∨ s = t + offset := by
  let d := distance o (along a b t)
  let coeff := distanceSquared a b
  have d₀ : 0 ≤ d := distance_nonneg _ _
  have coeff₀ : 0 < coeff := distanceSquared_pos hab
  have gap : 0 < r ^ 2 - d ^ 2 := by
    have pos : 0 < r + d := by linarith
    have h := mul_pos (sub_pos.mpr (show d < r from inside)) pos
    nlinarith
  let offset := Real.sqrt ((r ^ 2 - d ^ 2) / coeff)
  have offset₀ : 0 < offset := Real.sqrt_pos.mpr (div_pos gap coeff₀)
  have length : offset ^ 2 = (r ^ 2 - d ^ 2) / coeff := Real.sq_sqrt (div_nonneg gap.le coeff₀.le)
  refine ⟨offset, offset₀, fun s => ?_⟩
  have r₀ := d₀.trans (show d ≤ r from inside.le)
  rw [circle_line_intersection_parameter r₀ foot]
  change (s - t) ^ 2 * coeff = r ^ 2 - d ^ 2 ↔ _
  rw [← eq_div_iff coeff₀.ne', ← length, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

theorem chord_perpendicular_bisector (o a b : Point ℝ) :
    distance o a = distance o b ↔ dotAt (along a b (1 / 2)) o b = 0 := by
  have algebra : distanceSquared o a - distanceSquared o b =
      4 * dotAt (along a b (1 / 2)) o b := by
    unfold distanceSquared dotAt along
    dsimp only
    ring
  rw [← distance_sq o a, ← distance_sq o b] at algebra
  constructor
  · intro h
    rw [h] at algebra
    linarith
  · intro h
    rw [h] at algebra
    have h' := congrArg Real.sqrt (show distance o a ^ 2 = distance o b ^ 2 by linarith)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (distance_nonneg _ _), abs_of_nonneg (distance_nonneg _ _)] at h'

private theorem bisector_equation (p q o : Point ℝ) :
    distance o p = distance o q ↔
      lineValue (q.x - p.x) (q.y - p.y) ((p.x ^ 2 + p.y ^ 2 - q.x ^ 2 - q.y ^ 2) / 2) o = 0 := by
  rw [chord_perpendicular_bisector]
  have scaling : dotAt (along p q (1 / 2)) o q =
      lineValue (q.x - p.x) (q.y - p.y) ((p.x ^ 2 + p.y ^ 2 - q.x ^ 2 - q.y ^ 2) / 2) o / 2 := by
    unfold dotAt along lineValue
    dsimp only
    ring
  rw [scaling, div_eq_zero_iff]
  norm_num

theorem circumcircle_exists_unique {a b c : Point ℝ} (noncollinear : lineThrough a b c ≠ 0) :
    ∃ (o : Point ℝ) (r : ℝ), 0 < r ∧ distance o a = r ∧ distance o b = r ∧ distance o c = r ∧
      ∀ (p : Point ℝ) (s : ℝ), distance p a = s → distance p b = s → distance p c = s → p = o ∧ s = r := by
  have det : (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x) ≠ 0 := by
    convert neg_ne_zero.mpr noncollinear using 1
    unfold lineThrough
    ring
  obtain ⟨o, onAB, onAC, unique⟩ := line_intersection_exists_unique
    (b.x - a.x) (b.y - a.y) ((a.x ^ 2 + a.y ^ 2 - b.x ^ 2 - b.y ^ 2) / 2)
    (c.x - a.x) (c.y - a.y) ((a.x ^ 2 + a.y ^ 2 - c.x ^ 2 - c.y ^ 2) / 2) det
  have equiAB := (bisector_equation a b o).mpr onAB
  have equiAC := (bisector_equation a c o).mpr onAC
  have radius : 0 < distance o a := by
    apply distance_pos
    intro h
    have zero : distance o b = 0 := equiAB.symm.trans ((distance_eq_zero o a).mpr h)
    have ab : a = b := h.symm.trans ((distance_eq_zero o b).mp zero)
    subst b
    exact noncollinear (by simp [lineThrough])
  refine ⟨o, distance o a, radius, rfl, equiAB.symm, equiAC.symm, ?_⟩
  intro p s pa pb pc
  have same := unique p ((bisector_equation a b p).mp (pa.trans pb.symm))
    ((bisector_equation a c p).mp (pa.trans pc.symm))
  exact ⟨same, by rw [← pa, same]⟩

theorem tangent_iff_perpendicular_radius {a b o : Point ℝ} (hab : a ≠ b) :
    (∀ t, distance o (along a b t) = distance o a → t = 0) ↔ dotAt a o b = 0 := by
  have coeff := distanceSquared_pos hab
  have start : along a b 0 = a := by cases a; simp [along]
  have step : along a b 1 = b := by cases b; simp [along]
  constructor
  · intro unique
    let t := 2 * dotAt a o b / distanceSquared a b
    have ht : t * distanceSquared a b = 2 * dotAt a o b := div_mul_cancel₀ _ coeff.ne'
    have expand : distanceSquared o (along a b t) = distanceSquared o a +
        t * (t * distanceSquared a b - 2 * dotAt a o b) := by
      simp only [distanceSquared, along, dotAt]
      ring
    rw [ht, sub_self, mul_zero, add_zero] at expand
    have iz := unique t (congrArg Real.sqrt expand)
    rw [iz, zero_mul] at ht
    linarith
  · intro orthogonal t ht
    have foot : dotAt (along a b 0) o (along a b (0 + 1)) = 0 := by
      rw [zero_add, start, step]
      exact orthogonal
    have tangent : distance o (along a b 0) = distance o a := by rw [start]
    exact (circle_line_one_intersection hab foot tangent t).mp ht

private theorem lineThrough_along_iff {a b q : Point ℝ} (hab : a ≠ b) :
    lineThrough a b q = 0 ↔ ∃ t : ℝ, q = along a b t := by
  constructor
  · intro onLine
    have coeff := distanceSquared_pos hab
    let t := dotAt a b q / distanceSquared a b
    have pairing : t * distanceSquared a b = dotAt a b q := div_mul_cancel₀ _ coeff.ne'
    let dx := b.x - a.x
    let dy := b.y - a.y
    let x := q.x - a.x
    let y := q.y - a.y
    change t * (dx ^ 2 + dy ^ 2) = dx * x + dy * y at pairing
    change dy * x - dx * y = 0 at onLine
    have hx : (x - t * dx) * distanceSquared a b = 0 := by
      change (x - t * dx) * (dx ^ 2 + dy ^ 2) = 0
      linear_combination dy * onLine - dx * pairing
    have hy : (y - t * dy) * distanceSquared a b = 0 := by
      change (y - t * dy) * (dx ^ 2 + dy ^ 2) = 0
      linear_combination -dx * onLine - dy * pairing
    have eqX : q.x = (along a b t).x := by
      have h := (mul_eq_zero.mp hx).resolve_right coeff.ne'
      change q.x = a.x + t * dx
      dsimp only [x] at h
      linarith
    have eqY : q.y = (along a b t).y := by
      have h := (mul_eq_zero.mp hy).resolve_right coeff.ne'
      change q.y = a.y + t * dy
      dsimp only [y] at h
      linarith
    refine ⟨t, ?_⟩
    generalize along a b t = result at eqX eqY ⊢
    cases q
    cases result
    simp_all
  · rintro ⟨t, rfl⟩
    simp only [lineThrough, along]
    ring

theorem two_tangents_from_external_point {o p : Point ℝ} {r : ℝ} (hr : 0 < r)
    (outside : r < distance o p) :
    ∃ a b : Point ℝ, a ≠ b ∧
      (∀ q, (distance o q = r ∧ dotAt q o p = 0) ↔ q = a ∨ q = b) ∧
      distance a p = distance b p ∧ modelAngle a p o = modelAngle b p o ∧
      modelAngle a o p = modelAngle b o p := by
  have op : o ≠ p := by
    intro eq
    have h := (distance_eq_zero o p).mpr eq
    linarith
  let dx := p.x - o.x
  let dy := p.y - o.y
  let len := distanceSquared o p
  let k := r ^ 2 / len
  let h : Point ℝ := ⟨o.x + k * dx, o.y + k * dy⟩
  let j : Point ℝ := ⟨h.x - dy, h.y + dx⟩
  have len₀ : 0 < len := distanceSquared_pos op
  have lk : k * len = r ^ 2 := div_mul_cancel₀ _ len₀.ne'
  have k₀ : 0 < k := div_pos (sq_pos_of_pos hr) len₀
  have k₁ : k < 1 := by
    apply (div_lt_one₀ len₀).mpr
    change _ < distanceSquared o p
    rw [← distance_sq]
    nlinarith [mul_pos (sub_pos.mpr outside) (show 0 < distance o p + r by linarith)]
  have norm : distanceSquared h j = len := by
    simp only [distanceSquared, j, dx, dy, len]
    ring
  have hj : h ≠ j := fun eq => len₀.ne' (norm.symm.trans ((distanceSquared_eq_zero_iff _ _).mpr eq))
  have start : along h j 0 = h := by cases h; simp [along]
  have step : along h j 1 = j := by cases j; simp [along]
  have foot : dotAt (along h j 0) o (along h j (0 + 1)) = 0 := by
    rw [zero_add, start, step]
    simp only [dotAt, h, j]
    ring
  have inside : distance o (along h j 0) < r := by
    rw [start]
    have square : distance o h ^ 2 = k ^ 2 * len := by
      rw [distance_sq]
      simp only [distanceSquared, h, dx, dy, len]
      ring
    have smaller := mul_pos (mul_pos k₀ (sub_pos.mpr k₁)) len₀
    have strict : distance o h ^ 2 < r ^ 2 := by nlinarith only [square, smaller, lk]
    exact (sq_lt_sq.mp strict).trans_eq (abs_of_pos hr) |> fun e => (le_abs_self _).trans_lt e
  obtain ⟨offset, pos, secant⟩ := circle_line_two_intersections hj foot inside
  let a := along h j (-offset)
  let b := along h j offset
  have circleA : distance o a = r := (secant (-offset)).mpr (Or.inl (by ring))
  have circleB : distance o b = r := (secant offset).mpr (Or.inr (by ring))
  have distinct : a ≠ b := by
    intro eq
    have product := distanceSquared_along_line h j (-offset) offset
    change distanceSquared a b = _ at product
    rw [(distanceSquared_eq_zero_iff _ _).mpr eq, norm] at product
    exact (mul_pos (sq_pos_of_pos (by linarith : 0 < offset - -offset)) len₀).ne' product.symm
  have onLine (q : Point ℝ) : lineThrough h j q = dotAt o q p - k * len := by
    simp only [lineThrough, dotAt, h, j, dx, dy, len, distanceSquared]
    ring
  have dot_relation (q : Point ℝ) : dotAt q o p = distanceSquared o q - dotAt o q p := by
    unfold dotAt distanceSquared
    ring
  have contact (q : Point ℝ) (on : distance o q = r) : dotAt q o p = 0 ↔ lineThrough h j q = 0 := by
    rw [onLine, dot_relation, ← distance_sq, on, lk]
    constructor <;> intro eq <;> linarith
  have tangentA : dotAt a o p = 0 := (contact a circleA).mpr ((lineThrough_along_iff hj).mpr ⟨_, rfl⟩)
  have tangentB : dotAt b o p = 0 := (contact b circleB).mpr ((lineThrough_along_iff hj).mpr ⟨_, rfl⟩)
  have length (q : Point ℝ) (on : distance o q = r) (ortho : dotAt q o p = 0) :
      distance q p ^ 2 = distance o p ^ 2 - r ^ 2 := by
    have square := distanceSquared_sub_dot o q p
    rw [ortho, distanceSquared_comm q o, ← distance_sq, ← distance_sq, ← distance_sq, on] at square
    linarith
  have equalLengths : distance a p = distance b p := by
    have eq := congrArg Real.sqrt ((length a circleA tangentA).trans (length b circleB tangentB).symm)
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (distance_nonneg _ _)] using eq
  refine ⟨a, b, distinct, ?_, equalLengths, ?_, ?_⟩
  · intro q
    constructor
    · rintro ⟨circle, tangent⟩
      obtain ⟨t, rfl⟩ := (lineThrough_along_iff hj).mp ((contact q circle).mp tangent)
      rcases (secant t).mp circle with ht | ht
      · exact Or.inl (by rw [ht, zero_sub])
      · exact Or.inr (by rw [ht, zero_add])
    · rintro (rfl | rfl)
      · exact ⟨circleA, tangentA⟩
      · exact ⟨circleB, tangentB⟩
  · exact modelAngle_eq_of_sides (by simpa only [distance_comm p a, distance_comm p b] using equalLengths)
      rfl (by rw [distance_comm a o, distance_comm b o, circleA, circleB])
  · exact modelAngle_eq_of_sides (circleA.trans circleB.symm) rfl equalLengths

theorem two_circles_intersect_twice {o p : Point ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (near : |r₁ - r₂| < distance o p) (far : distance o p < r₁ + r₂) :
    ∃ a b : Point ℝ, a ≠ b ∧
      (∀ q, (distance o q = r₁ ∧ distance p q = r₂) ↔ q = a ∨ q = b) ∧
      (∃ t : ℝ, along a b (1 / 2) = along o p t) ∧ dotAt o a p = dotAt o b p := by
  let d := distance o p
  have positive : 0 < d := (abs_nonneg _).trans_lt near
  have different : o ≠ p := fun equal => positive.ne' ((distance_eq_zero o p).mpr equal)
  let dx := p.x - o.x
  let dy := p.y - o.y
  let len := distanceSquared o p
  let t := (r₁ ^ 2 - r₂ ^ 2 + len) / (2 * len)
  let h := along o p t
  let j : Point ℝ := ⟨h.x - dy, h.y + dx⟩
  have lenPositive : 0 < len := distanceSquared_pos different
  have lenEq : d ^ 2 = len := distance_sq o p
  have projection : 2 * (t * len) = r₁ ^ 2 - r₂ ^ 2 + len := by
    unfold t
    field_simp [lenPositive.ne']
  have norm : distanceSquared h j = len := by
    simp only [distanceSquared, j, dx, dy, len]
    ring
  have hj : h ≠ j := fun equal => lenPositive.ne' (norm.symm.trans ((distanceSquared_eq_zero_iff _ _).mpr equal))
  have start : along h j 0 = h := by cases h; simp [along]
  have step : along h j 1 = j := by cases j; simp [along]
  have foot : dotAt (along h j 0) o (along h j (0 + 1)) = 0 := by
    rw [zero_add, start, step]
    simp only [dotAt, j, h, along, dx, dy]
    ring
  have left := abs_lt.mp near
  have low : |d - r₁| < r₂ := abs_lt.mpr ⟨by linarith only [left.2], by linarith only [far]⟩
  have high : r₂ < d + r₁ := by linarith only [left.1]
  have lowerSquare : (d - r₁) ^ 2 < r₂ ^ 2 := sq_lt_sq.mpr (by simpa only [abs_of_pos hr₂] using low)
  have upperSquare : r₂ ^ 2 < (d + r₁) ^ 2 :=
    sq_lt_sq.mpr (by simpa only [abs_of_pos hr₂, abs_of_pos (add_pos positive hr₁)] using high)
  have signedProjection : 2 * d * (t * d) = r₁ ^ 2 - r₂ ^ 2 + d ^ 2 := by
    linear_combination projection + (2 * t - 1) * lenEq
  have horizontal : |t * d| < r₁ := by
    apply abs_lt.mpr
    have scalePositive : 0 < 2 * d := by positivity
    exact ⟨(mul_lt_mul_iff_of_pos_left scalePositive).mp (by nlinarith only [signedProjection, upperSquare]),
      (mul_lt_mul_iff_of_pos_left scalePositive).mp (by nlinarith only [signedProjection, lowerSquare])⟩
  have hDistance : distance o h ^ 2 = (t * d) ^ 2 := by
    rw [distance_sq, mul_pow, lenEq]
    unfold h len
    simp only [distanceSquared, along]
    ring
  have inside : distance o (along h j 0) < r₁ := by
    rw [start]
    have square : distance o h ^ 2 < r₁ ^ 2 := by
      rw [hDistance]
      exact sq_lt_sq.mpr (by simpa only [abs_of_pos hr₁] using horizontal)
    simpa only [abs_of_nonneg (distance_nonneg _ _), abs_of_pos hr₁] using sq_lt_sq.mp square
  obtain ⟨offset, offsetPositive, secant⟩ := circle_line_two_intersections hj foot inside
  let a := along h j (-offset)
  let b := along h j offset
  have onA : distance o a = r₁ := (secant (-offset)).mpr (Or.inl (by ring))
  have onB : distance o b = r₁ := (secant offset).mpr (Or.inr (by ring))
  have separated : a ≠ b := by
    intro equal
    have squared := distanceSquared_along_line h j (-offset) offset
    change distanceSquared a b = _ at squared
    rw [(distanceSquared_eq_zero_iff _ _).mpr equal, norm] at squared
    exact (mul_pos (sq_pos_of_pos (by linarith : 0 < offset - -offset)) lenPositive).ne' squared.symm
  have onLine (q : Point ℝ) : lineThrough h j q = dotAt o q p - t * len := by
    simp only [lineThrough, dotAt, h, j, along, dx, dy, len, distanceSquared]
    ring
  have secondCircle (q : Point ℝ) (firstCircle : distance o q = r₁) :
      distance p q = r₂ ↔ lineThrough h j q = 0 := by
    have identity : distance p q ^ 2 = r₁ ^ 2 + len - 2 * dotAt o q p := by
      rw [← firstCircle, distance_sq, distance_sq]
      unfold len distanceSquared dotAt
      ring
    rw [onLine, ← sq_eq_sq₀ (distance_nonneg _ _) hr₂.le, identity]
    constructor <;> intro equal <;> linarith only [projection, equal]
  have common (s : ℝ) (firstCircle : distance o (along h j s) = r₁) :
      distance p (along h j s) = r₂ :=
    (secondCircle _ firstCircle).mpr ((lineThrough_along_iff hj).mpr ⟨s, rfl⟩)
  refine ⟨a, b, separated, fun q => ?_, ⟨t, ?_⟩, ?_⟩
  · constructor
    · rintro ⟨firstCircle, second⟩
      obtain ⟨s, rfl⟩ := (lineThrough_along_iff hj).mp ((secondCircle q firstCircle).mp second)
      rcases (secant s).mp firstCircle with value | value
      · exact Or.inl (by rw [value, zero_sub])
      · exact Or.inr (by rw [value, zero_add])
    · rintro (rfl | rfl)
      · exact ⟨onA, common (-offset) onA⟩
      · exact ⟨onB, common offset onB⟩
  · change along (along h j (-offset)) (along h j offset) (1 / 2) = h
    cases h
    simp only [along]
    congr 1 <;> ring
  · have normal (s : ℝ) : dotAt o (along h j s) p = t * len := by
      have line : lineThrough h j (along h j s) = 0 := (lineThrough_along_iff hj).mpr ⟨s, rfl⟩
      rw [onLine] at line
      exact sub_eq_zero.mp line
    exact (normal (-offset)).trans (normal offset).symm

theorem thales_right_angle {a p b : Point ℝ} (ha : p ≠ a) (hb : p ≠ b)
    (onCircle : distance (along a b (1 / 2)) p = distance (along a b (1 / 2)) a) :
    modelAngle a p b = Real.pi / 2 := by
  apply (modelAngle_eq_right_iff ha hb).mpr
  have squared := congrArg (fun v : ℝ => v ^ 2) onCircle
  rw [distance_sq, distance_sq] at squared
  simp only [distanceSquared, dotAt, along] at squared ⊢
  nlinarith

theorem chord_eq_two_radius_mul_sin {a p b o : Point ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : p ≠ a) (hb : p ≠ b) (ra : distance o a = r) (rb : distance o b = r) (rp : distance o p = r) :
    distance a b = 2 * r * Real.sin (modelAngle a p b) := by
  have centerRadius : distanceSquared p o = r ^ 2 := by rw [distanceSquared_comm, ← distance_sq, rp]
  have equalRadiusA : distanceSquared o a = distanceSquared o p := by rw [← distance_sq, ← distance_sq, ra, rp]
  have equalRadiusB : distanceSquared o b = distanceSquared o p := by rw [← distance_sq, ← distance_sq, rb, rp]
  have dotA : 2 * dotAt p o a = distanceSquared p a := by
    have law := distanceSquared_sub_dot o p a
    rw [equalRadiusA, distanceSquared_comm o p] at law
    linarith
  have dotB : 2 * dotAt p o b = distanceSquared p b := by
    have law := distanceSquared_sub_dot o p b
    rw [equalRadiusB, distanceSquared_comm o p] at law
    linarith
  have identity : 4 * distanceSquared p o * determinantAt p a b ^ 2 =
      (2 * dotAt p o a) ^ 2 * distanceSquared p b + (2 * dotAt p o b) ^ 2 * distanceSquared p a -
        2 * (2 * dotAt p o a) * (2 * dotAt p o b) * dotAt p a b := by
    simp only [distanceSquared, determinantAt, dotAt]
    ring
  rw [centerRadius, dotA, dotB] at identity
  have squared : (2 * r * |determinantAt p a b|) ^ 2 =
      (distance a b * (distance p a * distance p b)) ^ 2 := by
    simp only [mul_pow, sq_abs, distance_sq]
    rw [distanceSquared_sub_dot a p b]
    linear_combination identity
  have h := congrArg Real.sqrt squared
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * r) (abs_nonneg _)),
    abs_of_nonneg (mul_nonneg (distance_nonneg _ _) (mul_nonneg (distance_nonneg _ _) (distance_nonneg _ _))),
    ← sin_modelAngle_mul_legs ha hb, ← mul_assoc] at h
  exact (mul_right_cancel₀ (mul_ne_zero (distance_pos ha).ne' (distance_pos hb).ne') h).symm

theorem extended_sine_rule {a p b o : Point ℝ} {r : ℝ} (hr : 0 < r)
    (ha : p ≠ a) (hb : p ≠ b) (hab : a ≠ b)
    (ra : distance o a = r) (rb : distance o b = r) (rp : distance o p = r) :
    distance a b / Real.sin (modelAngle a p b) = 2 * r := by
  have chord := chord_eq_two_radius_mul_sin hr.le ha hb ra rb rp
  have nonzero : Real.sin (modelAngle a p b) ≠ 0 := by
    intro h
    rw [h, mul_zero] at chord
    exact (distance_pos hab).ne' chord
  exact (div_eq_iff nonzero).mpr chord

private theorem lineThrough_eq_neg_determinant (a b z : Point ℝ) :
    lineThrough a b z = -determinantAt z a b := by
  unfold lineThrough determinantAt
  ring

private theorem chord_dot_projection (a b o z : Point ℝ) :
    dotAt z a b - 2 * dotAt (along a b (1 / 2)) o z =
      distanceSquared o z - (distanceSquared o a + distanceSquared o b) / 2 := by
  simp only [dotAt, distanceSquared, along]
  ring

private theorem perpendicular_bisector_projection {a b o : Point ℝ}
    (orthogonal : dotAt (along a b (1 / 2)) o b = 0) (z : Point ℝ) :
    distanceSquared a b * dotAt (along a b (1 / 2)) o z = determinantAt a b o * determinantAt z a b := by
  simp only [distanceSquared, dotAt, determinantAt, along] at orthogonal ⊢
  linear_combination 2 * ((b.x - a.x) * (z.x - (a.x + 1 / 2 * (b.x - a.x))) +
    (b.y - a.y) * (z.y - (a.y + 1 / 2 * (b.y - a.y)))) * orthogonal

theorem inscribed_angle_by_side {a p b o : Point ℝ} {r : ℝ} (hr : 0 < r)
    (ha : p ≠ a) (hb : p ≠ b) (ra : distance o a = r) (rb : distance o b = r) (rp : distance o p = r) :
    let side := dotAt (along a b (1 / 2)) o p
    (0 ≤ side → modelAngle a p b = modelAngle a o b / 2) ∧
      (side ≤ 0 → modelAngle a p b = Real.pi - modelAngle a o b / 2) := by
  dsimp only
  let half := modelAngle a o b / 2
  let inscribed := modelAngle a p b
  have oa : o ≠ a := by intro h; exact hr.ne' (ra.symm.trans ((distance_eq_zero _ _).mpr h))
  have ob : o ≠ b := by intro h; exact hr.ne' (rb.symm.trans ((distance_eq_zero _ _).mpr h))
  have half₀ : 0 ≤ half := div_nonneg (Real.arccos_nonneg _) (by norm_num)
  have half₁ : half ≤ Real.pi / 2 := by
    dsimp only [half]
    exact div_le_div_of_nonneg_right (Real.arccos_le_pi _) (by norm_num)
  have inscribed₀ : 0 ≤ inscribed := Real.arccos_nonneg _
  have inscribed₁ : inscribed ≤ Real.pi := Real.arccos_le_pi _
  have law := cosine_rule oa ob
  rw [ra, rb, show modelAngle a o b = 2 * half by unfold half; ring, Real.cos_two_mul_eq_one_sub] at law
  have squared : distance a b ^ 2 = (2 * r * Real.sin half) ^ 2 := by linear_combination law
  have sin₀ := Real.sin_nonneg_of_nonneg_of_le_pi half₀ (by linarith [Real.pi_pos] : half ≤ Real.pi)
  have chord := congrArg Real.sqrt squared
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (distance_nonneg _ _),
    abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * r) sin₀)] at chord
  have equalSine : Real.sin inscribed = Real.sin half := by
    apply mul_left_cancel₀ (show 2 * r ≠ 0 by positivity)
    exact (chord_eq_two_radius_mul_sin hr.le ha hb ra rb rp).symm.trans chord
  have projection : dotAt p a b = 2 * dotAt (along a b (1 / 2)) o p := by
    have identity := chord_dot_projection a b o p
    rw [← distance_sq, ← distance_sq, ← distance_sq, ra, rb, rp] at identity
    linarith
  have denom : 0 < distance p a * distance p b := mul_pos (distance_pos ha) (distance_pos hb)
  have halfMem : half ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], half₁⟩
  constructor
  · intro side
    have angleBound : inscribed ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr
      (div_nonneg (by rw [projection]; linarith) denom.le)
    exact Real.strictMonoOn_sin.injOn ⟨by linarith [Real.pi_pos], angleBound⟩ halfMem equalSine
  · intro side
    have angleBound : Real.pi / 2 ≤ inscribed := Real.pi_div_two_le_arccos.mpr
      (div_nonpos_of_nonpos_of_nonneg (by rw [projection]; linarith) denom.le)
    have eq := Real.strictMonoOn_sin.injOn
      (show Real.pi - inscribed ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [Real.pi_pos], by linarith⟩)
      halfMem ((Real.sin_pi_sub inscribed).trans equalSine)
    change inscribed = Real.pi - half
    linarith

theorem cyclic_opposite_angles_supplementary {a b p q o : Point ℝ} {r : ℝ}
    (hr : 0 < r) (hab : a ≠ b) (pa : p ≠ a) (pb : p ≠ b) (qa : q ≠ a) (qb : q ≠ b)
    (opposite : lineThrough a b p * lineThrough a b q < 0)
    (ra : distance o a = r) (rb : distance o b = r) (rp : distance o p = r) (rq : distance o q = r) :
    modelAngle a p b + modelAngle a q b = Real.pi := by
  let m := along a b (1 / 2)
  let len := distanceSquared a b
  let normal := determinantAt a b o
  have len₀ : 0 < len := distanceSquared_pos hab
  have orthogonal : dotAt m o b = 0 := (chord_perpendicular_bisector o a b).mp (ra.trans rb.symm)
  have product : determinantAt p a b * determinantAt q a b < 0 := by
    rwa [lineThrough_eq_neg_determinant, lineThrough_eq_neg_determinant, neg_mul_neg] at opposite
  have hp : len * dotAt m o p = normal * determinantAt p a b := perpendicular_bisector_projection orthogonal p
  have hq : len * dotAt m o q = normal * determinantAt q a b := perpendicular_bisector_projection orthogonal q
  have bound : dotAt m o p * dotAt m o q ≤ 0 := by
    have scaled : len ^ 2 * (dotAt m o p * dotAt m o q) = normal ^ 2 * (determinantAt p a b * determinantAt q a b) := by
      calc
        _ = (len * dotAt m o p) * (len * dotAt m o q) := by ring
        _ = _ := by rw [hp, hq]; ring
    exact nonpos_of_mul_nonpos_right (scaled ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg normal) product.le)
      (pow_pos len₀ 2)
  have halvesP := inscribed_angle_by_side hr pa pb ra rb rp
  have halvesQ := inscribed_angle_by_side hr qa qb ra rb rq
  rcases mul_nonpos_iff.mp bound with ⟨p₀, q₀⟩ | ⟨p₀, q₀⟩
  · rw [halvesP.1 p₀, halvesQ.2 q₀]
    ring
  · rw [halvesP.2 p₀, halvesQ.1 q₀]
    ring

private theorem modelAngle_mem_Ioo_of_nonzero_det {a p b : Point ℝ} (ha : p ≠ a) (hb : p ≠ b)
    (det : determinantAt p a b ≠ 0) :
    modelAngle a p b ∈ Set.Ioo 0 Real.pi := by
  have sine := sin_modelAngle_mul_legs ha hb
  have pos : 0 < Real.sin (modelAngle a p b) := by
    by_contra! h
    have h' := mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg (distance_nonneg p a) (distance_nonneg p b))
    rw [sine] at h'
    exact (not_le_of_gt (abs_pos.mpr det)) h'
  exact ⟨lt_of_le_of_ne (Real.arccos_nonneg _) (by intro h; rw [← h, Real.sin_zero] at pos; exact lt_irrefl _ pos),
    lt_of_le_of_ne (Real.arccos_le_pi _) (by intro h; rw [h, Real.sin_pi] at pos; exact lt_irrefl _ pos)⟩

theorem tangent_chord_angle {a b p o t : Point ℝ} {r : ℝ}
    (hab : a ≠ b) (pa : p ≠ a) (pb : p ≠ b) (atangent : a ≠ t)
    (ra : distance o a = r) (rb : distance o b = r) (rp : distance o p = r)
    (tangent : dotAt a o t = 0) (opposite : lineThrough a b t * lineThrough a b p < 0) :
    modelAngle t a b = modelAngle a p b := by
  let dt := determinantAt a t b
  let dp := determinantAt p a b
  let len := distanceSquared a b
  let normal := determinantAt a b o
  have len₀ : 0 < len := distanceSquared_pos hab
  have signs : 0 < dt * dp := by
    have h : lineThrough a b t = dt := by unfold lineThrough dt determinantAt; ring
    rw [h, lineThrough_eq_neg_determinant] at opposite
    change dt * -dp < 0 at opposite
    rwa [mul_neg, neg_lt_zero] at opposite
  have dt₀ : dt ≠ 0 := (mul_ne_zero_iff.mp signs.ne').1
  have dp₀ : dp ≠ 0 := (mul_ne_zero_iff.mp signs.ne').2
  have radiusDot : 2 * dotAt a o b = len := by
    have triangle := distanceSquared_sub_dot o a b
    rw [distanceSquared_comm a o, ← distance_sq, ← distance_sq, ra, rb] at triangle
    dsimp only [len]
    linarith
  have tangentRatio : len * dotAt a t b = 2 * normal * dt := by
    have identity : 2 * dotAt a o b * dotAt a t b - 2 * normal * dt = 2 * len * dotAt a o t := by
      simp only [dotAt, determinantAt, distanceSquared, normal, dt, len]
      ring
    rw [radiusDot, tangent, mul_zero] at identity
    linarith
  have onCircle := chord_dot_projection a b o p
  rw [← distance_sq, ← distance_sq, ← distance_sq, ra, rb, rp] at onCircle
  have projected := perpendicular_bisector_projection ((chord_perpendicular_bisector o a b).mp (ra.trans rb.symm)) p
  change len * dotAt (along a b (1 / 2)) o p = normal * dp at projected
  have circleRatio : len * dotAt p a b = 2 * normal * dp := by
    have h : dotAt p a b = 2 * dotAt (along a b (1 / 2)) o p := by linarith
    linear_combination len * h + 2 * projected
  have compare : dp * dotAt a t b = dt * dotAt p a b := by
    apply mul_left_cancel₀ len₀.ne'
    linear_combination dp * tangentRatio - dt * circleRatio
  have unsigned : |dp| * dotAt a t b = |dt| * dotAt p a b := by
    rcases mul_pos_iff.mp signs with ⟨ht, hp⟩ | ⟨ht, hp⟩
    · simpa only [abs_of_pos ht, abs_of_pos hp] using compare
    · simpa only [abs_of_neg ht, abs_of_neg hp, neg_mul] using congrArg Neg.neg compare
  let u := modelAngle t a b
  let v := modelAngle a p b
  let lt := distance a t * distance a b
  let lp := distance p a * distance p b
  have lt₀ : lt ≠ 0 := mul_ne_zero (distance_pos atangent).ne' (distance_pos hab).ne'
  have lp₀ : lp ≠ 0 := mul_ne_zero (distance_pos pa).ne' (distance_pos pb).ne'
  have sinT : Real.sin u * lt = |dt| := sin_modelAngle_mul_legs atangent hab
  have sinP : Real.sin v * lp = |dp| := sin_modelAngle_mul_legs pa pb
  have cosT : Real.cos u * lt = dotAt a t b := cos_modelAngle_mul_legs atangent hab
  have cosP : Real.cos v * lp = dotAt p a b := cos_modelAngle_mul_legs pa pb
  rw [← sinT, ← sinP, ← cosT, ← cosP] at unsigned
  have cross : Real.sin u * Real.cos v = Real.cos u * Real.sin v := by
    apply mul_right_cancel₀ (mul_ne_zero lt₀ lp₀)
    linear_combination -unsigned
  have diff : Real.sin (u - v) = 0 := by rw [Real.sin_sub, cross, sub_self]
  have uRange := modelAngle_mem_Ioo_of_nonzero_det atangent hab dt₀
  have vRange := modelAngle_mem_Ioo_of_nonzero_det pa pb dp₀
  change u = v
  rcases lt_trichotomy u v with lt | equal | gt
  · have pos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr lt) (by linarith [uRange.1, vRange.2] : v - u < Real.pi)
    rw [← neg_sub, Real.sin_neg, diff, neg_zero] at pos
    exact False.elim (lt_irrefl _ pos)
  · exact equal
  · have pos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr gt) (by linarith [uRange.2, vRange.1] : u - v < Real.pi)
    rw [diff] at pos
    exact False.elim (lt_irrefl _ pos)

private theorem concyclic_of_signed_chord_ratio {a b p q o : Point ℝ} {r : ℝ} (hab : a ≠ b)
    (nonzero : determinantAt p a b ≠ 0)
    (signed : determinantAt p a b * dotAt q a b = determinantAt q a b * dotAt p a b)
    (ra : distance o a = r) (rb : distance o b = r) (rp : distance o p = r) :
    distance o q = r := by
  let m := along a b (1 / 2)
  let len := distanceSquared a b
  let normal := determinantAt a b o
  let dp := determinantAt p a b
  let dq := determinantAt q a b
  have orthogonal : dotAt m o b = 0 := (chord_perpendicular_bisector o a b).mp (ra.trans rb.symm)
  have signedProjection : dp * dotAt m o q = dq * dotAt m o p := by
    apply mul_left_cancel₀ (show len ≠ 0 from (distanceSquared_pos hab).ne')
    have hp : len * dotAt m o p = normal * dp := perpendicular_bisector_projection orthogonal p
    have hq : len * dotAt m o q = normal * dq := perpendicular_bisector_projection orthogonal q
    linear_combination dp * hq - dq * hp
  have offCircle (z : Point ℝ) :
      dotAt z a b - 2 * dotAt m o z = distanceSquared o z - r ^ 2 := by
    have identity := chord_dot_projection a b o z
    rw [← distance_sq o a, ← distance_sq o b, ra, rb] at identity
    linarith
  have pZero := offCircle p
  rw [← distance_sq, rp, sub_self] at pZero
  have qZero : distanceSquared o q - r ^ 2 = 0 := by
    apply mul_left_cancel₀ (show dp ≠ 0 from nonzero)
    change dp * dotAt q a b = dq * dotAt p a b at signed
    linear_combination signed - 2 * signedProjection + dq * pZero - dp * offCircle q
  have r₀ := rp ▸ distance_nonneg o p
  have root := congrArg Real.sqrt (sub_eq_zero.mp qZero)
  rwa [← distance_sq, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (distance_nonneg _ _), abs_of_nonneg r₀] at root

private theorem chord_angles_nondegenerate {a b z : Point ℝ} (nonzero : determinantAt z a b ≠ 0) :
    z ≠ a ∧ z ≠ b := by
  constructor <;> (rintro rfl; simp [determinantAt] at nonzero)

theorem concyclic_of_same_side_equal_angles {a b p q o : Point ℝ} {r : ℝ}
    (sameSide : 0 < lineThrough a b p * lineThrough a b q)
    (equalAngle : modelAngle a p b = modelAngle a q b)
    (ra : distance o a = r) (rb : distance o b = r) (rp : distance o p = r) :
    distance o q = r := by
  have hab : a ≠ b := by
    rintro rfl
    simp [lineThrough] at sameSide
  have detSide : 0 < determinantAt p a b * determinantAt q a b := by
    rwa [lineThrough_eq_neg_determinant, lineThrough_eq_neg_determinant, neg_mul_neg] at sameSide
  let dp := determinantAt p a b
  let dq := determinantAt q a b
  have dp₀ : dp ≠ 0 := (mul_ne_zero_iff.mp detSide.ne').1
  have dq₀ : dq ≠ 0 := (mul_ne_zero_iff.mp detSide.ne').2
  obtain ⟨pa, pb⟩ := chord_angles_nondegenerate dp₀
  obtain ⟨qa, qb⟩ := chord_angles_nondegenerate dq₀
  have sinP := sin_modelAngle_mul_legs pa pb
  have sinQ := sin_modelAngle_mul_legs qa qb
  rw [← equalAngle] at sinQ
  have cosP := cos_modelAngle_mul_legs pa pb
  have cosQ := cos_modelAngle_mul_legs qa qb
  rw [← equalAngle] at cosQ
  have sameCot : |dp| * dotAt q a b = |dq| * dotAt p a b := by
    rw [← cosP, ← cosQ]
    rw [show |dp| = _ from sinP.symm, show |dq| = _ from sinQ.symm]
    ring
  have signed : dp * dotAt q a b = dq * dotAt p a b := by
    rcases mul_pos_iff.mp (show 0 < dp * dq from detSide) with ⟨posP, posQ⟩ | ⟨negP, negQ⟩
    · simpa only [abs_of_pos posP, abs_of_pos posQ] using sameCot
    · rw [abs_of_neg negP, abs_of_neg negQ, neg_mul, neg_mul] at sameCot
      exact neg_injective sameCot
  exact concyclic_of_signed_chord_ratio hab dp₀ signed ra rb rp

theorem concyclic_of_supplementary_opposite_angles {a b p q o : Point ℝ} {r : ℝ}
    (opposite : lineThrough a b p * lineThrough a b q < 0)
    (supplementary : modelAngle a p b + modelAngle a q b = Real.pi)
    (ra : distance o a = r) (rb : distance o b = r) (rp : distance o p = r) :
    distance o q = r := by
  have hab : a ≠ b := by
    rintro rfl
    simp [lineThrough] at opposite
  let dp := determinantAt p a b
  let dq := determinantAt q a b
  have signs : dp * dq < 0 := by
    rwa [lineThrough_eq_neg_determinant, lineThrough_eq_neg_determinant, neg_mul_neg] at opposite
  have dp₀ : dp ≠ 0 := (mul_ne_zero_iff.mp signs.ne).1
  have dq₀ : dq ≠ 0 := (mul_ne_zero_iff.mp signs.ne).2
  obtain ⟨pa, pb⟩ := chord_angles_nondegenerate dp₀
  obtain ⟨qa, qb⟩ := chord_angles_nondegenerate dq₀
  have substitute : modelAngle a q b = Real.pi - modelAngle a p b := by linarith
  have sinP := sin_modelAngle_mul_legs pa pb
  have sinQ := sin_modelAngle_mul_legs qa qb
  have cosP := cos_modelAngle_mul_legs pa pb
  have cosQ := cos_modelAngle_mul_legs qa qb
  rw [substitute, Real.sin_pi_sub] at sinQ
  rw [substitute, Real.cos_pi_sub] at cosQ
  have ratio : |dp| * dotAt q a b = -(|dq| * dotAt p a b) := by
    rw [← cosP, ← cosQ, show |dp| = _ from sinP.symm, show |dq| = _ from sinQ.symm]
    ring
  have signed : dp * dotAt q a b = dq * dotAt p a b := by
    rcases mul_neg_iff.mp signs with ⟨posP, negQ⟩ | ⟨negP, posQ⟩
    · rwa [abs_of_pos posP, abs_of_neg negQ, neg_mul, neg_neg] at ratio
    · rw [abs_of_neg negP, abs_of_pos posQ, neg_mul] at ratio
      exact neg_injective ratio
  exact concyclic_of_signed_chord_ratio hab dp₀ signed ra rb rp

end MathTraverse.CoordinateGeometry
