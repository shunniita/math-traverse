module

public import Lean

@[expose] public section

namespace MathTraverse.CoordinateGeometry

open Std Lean.Grind

structure Point (R : Type) where
  x : R
  y : R

section

variable {R : Type} [Field R]

def distanceSquared (p q : Point R) : R :=
  (q.x - p.x) ^ 2 + (q.y - p.y) ^ 2

def along (a b : Point R) (t : R) : Point R :=
  ⟨a.x + t * (b.x - a.x), a.y + t * (b.y - a.y)⟩

def dotAt (o a b : Point R) : R :=
  (a.x - o.x) * (b.x - o.x) + (a.y - o.y) * (b.y - o.y)

theorem distanceSquared_comm (p q : Point R) :
    distanceSquared p q = distanceSquared q p := by
  unfold distanceSquared
  grind

theorem distanceSquared_along_line (a b : Point R) (s t : R) :
    distanceSquared (along a b s) (along a b t) = (t - s) ^ 2 * distanceSquared a b := by
  simp only [distanceSquared, along]
  grind

theorem distanceSquared_sub_dot (a o b : Point R) :
    distanceSquared a b = distanceSquared o a + distanceSquared o b - 2 * dotAt o a b := by
  unfold distanceSquared dotAt
  grind

theorem pythagoras_iff_orthogonal (a o b : Point R) (h₂ : (2 : R) ≠ 0) :
    distanceSquared a b = distanceSquared o a + distanceSquared o b ↔ dotAt o a b = 0 := by
  have expansion := distanceSquared_sub_dot a o b
  constructor
  · intro h
    have hzero : 2 * dotAt o a b = 0 := by grind
    have hcancel := congrArg (fun t : R => t * (2 : R)⁻¹) hzero
    have hinv := Field.mul_inv_cancel h₂
    grind
  · intro h
    grind

theorem midpoint_coordinates (a b : Point R) (h₂ : (2 : R) ≠ 0) :
    along a b (1 / 2) = ⟨(a.x + b.x) / 2, (a.y + b.y) / 2⟩ := by
  have hhalf : (1 : R) / 2 * 2 = 1 := Field.div_mul_cancel h₂
  have hx : a.x + 1 / 2 * (b.x - a.x) = (a.x + b.x) / 2 := by
    simp only [Field.div_eq_mul_inv] at hhalf ⊢
    grind
  have hy : a.y + 1 / 2 * (b.y - a.y) = (a.y + b.y) / 2 := by
    simp only [Field.div_eq_mul_inv] at hhalf ⊢
    grind
  unfold along
  rw [hx, hy]

theorem midpoint_equidistant (a b : Point R) (h₂ : (2 : R) ≠ 0) :
    distanceSquared a (along a b (1 / 2)) = distanceSquared (along a b (1 / 2)) b := by
  have hhalf : (1 : R) / 2 * 2 = 1 := Field.div_mul_cancel h₂
  unfold distanceSquared along
  dsimp
  grind

theorem foot_dot (a b p : Point R) (t : R) :
    dotAt (along a b t) p (along a b (t + 1)) =
      dotAt a p b - t * distanceSquared a b := by
    unfold dotAt along distanceSquared
    dsimp
    grind

theorem perpendicular_foot (a b p : Point R) (hab : distanceSquared a b ≠ 0) :
    ∃ t, dotAt (along a b t) p (along a b (t + 1)) = 0 ∧
      ∀ s, dotAt (along a b s) p (along a b (s + 1)) = 0 → s = t := by
  let t := dotAt a p b / distanceSquared a b
  have ht : t * distanceSquared a b = dotAt a p b := Field.div_mul_cancel hab
  refine ⟨t, by rw [foot_dot, ht]; grind, ?_⟩
  intro s hs
  rw [foot_dot] at hs
  have heq : s * distanceSquared a b = t * distanceSquared a b := by
    rw [ht]
    grind
  have hcancel := congrArg (fun v => v * (distanceSquared a b)⁻¹) heq
  have hinv := Field.mul_inv_cancel hab
  grind

theorem distanceSquared_from_foot (a b p : Point R) (t s : R)
    (h : dotAt (along a b t) p (along a b (t + 1)) = 0) :
    distanceSquared p (along a b s) =
      distanceSquared p (along a b t) + (s - t) ^ 2 * distanceSquared a b := by
  rw [foot_dot] at h
  have mixed : (s - t) * (dotAt a p b - t * distanceSquared a b) = 0 := by rw [h]; grind
  simp only [dotAt, distanceSquared, along] at mixed ⊢
  grind

section Ordered

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem distanceSquared_pos {a b : Point R} (hab : a ≠ b) : 0 < distanceSquared a b := by
  have hx : 0 ≤ (b.x - a.x) ^ 2 := OrderedRing.sq_nonneg
  have hy : 0 ≤ (b.y - a.y) ^ 2 := OrderedRing.sq_nonneg
  by_cases he : b.x - a.x = 0
  · have hny : b.y - a.y ≠ 0 := by
      intro hey
      apply hab
      have ex : a.x = b.x := by grind
      have ey : a.y = b.y := by grind
      cases a
      cases b
      simp_all
    have hp := OrderedRing.sq_pos hny
    unfold distanceSquared
    grind
  · have hp := OrderedRing.sq_pos he
    unfold distanceSquared
    grind

theorem distanceSquared_eq_zero_iff (a b : Point R) :
    distanceSquared a b = 0 ↔ a = b := by
  constructor
  · intro h
    by_cases he : a = b
    · exact he
    · have hp := distanceSquared_pos he
      grind
  · intro h
    subst b
    unfold distanceSquared
    grind

theorem cauchy_schwarz_squared (x₁ y₁ x₂ y₂ : R) :
    (x₁ * x₂ + y₁ * y₂) ^ 2 ≤ (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by
  have h : 0 ≤ (x₁ * y₂ - x₂ * y₁) ^ 2 := OrderedRing.sq_nonneg
  have identity : (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) =
      (x₁ * x₂ + y₁ * y₂) ^ 2 + (x₁ * y₂ - x₂ * y₁) ^ 2 := by grind
  rw [identity]
  grind

private theorem le_of_sq_le_sq {x y : R} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · have hpos : 0 < (x - y) * (x + y) :=
      OrderedRing.mul_pos (by grind) (by grind)
    have identity : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by grind
    rw [identity] at hpos
    grind

theorem triangle_inequality (p q r : Point R) (pq qr pr : R)
    (hpq : 0 ≤ pq) (hqr : 0 ≤ qr)
    (squarePQ : pq ^ 2 = distanceSquared p q)
    (squareQR : qr ^ 2 = distanceSquared q r)
    (squarePR : pr ^ 2 = distanceSquared p r) : pr ≤ pq + qr := by
  let x₁ := q.x - p.x
  let y₁ := q.y - p.y
  let x₂ := r.x - q.x
  let y₂ := r.y - q.y
  have dotSq := cauchy_schwarz_squared x₁ y₁ x₂ y₂
  change (x₁ * x₂ + y₁ * y₂) ^ 2 ≤ distanceSquared p q * distanceSquared q r at dotSq
  rw [← squarePQ, ← squareQR] at dotSq
  have dots : (pq * qr) ^ 2 = pq ^ 2 * qr ^ 2 := by grind
  rw [← dots] at dotSq
  have dot := le_of_sq_le_sq (OrderedRing.mul_nonneg hpq hqr) dotSq
  have expanded : distanceSquared p r =
      distanceSquared p q + distanceSquared q r + 2 * (x₁ * x₂ + y₁ * y₂) := by
    dsimp only [distanceSquared, x₁, y₁, x₂, y₂]
    grind
  apply le_of_sq_le_sq (by grind)
  rw [squarePR, expanded, ← squarePQ, ← squareQR]
  have sqSum : (pq + qr) ^ 2 = pq ^ 2 + qr ^ 2 + 2 * (pq * qr) := by grind
  rw [sqSum]
  grind

theorem foot_strictly_closer {a b p : Point R} (hab : a ≠ b) {t s : R} (hst : s ≠ t)
    (h : dotAt (along a b t) p (along a b (t + 1)) = 0) :
    distanceSquared p (along a b t) < distanceSquared p (along a b s) := by
  have hsub : s - t ≠ 0 := by grind
  have hpos := OrderedRing.mul_pos (OrderedRing.sq_pos hsub) (distanceSquared_pos hab)
  rw [distanceSquared_from_foot a b p t s h]
  grind

end Ordered

def lineValue (a b c : R) (p : Point R) : R := a * p.x + b * p.y + c

def lineThrough (p q x : Point R) : R :=
  (q.y - p.y) * (x.x - p.x) - (q.x - p.x) * (x.y - p.y)

theorem lineThrough_endpoints (p q : Point R) : lineThrough p q p = 0 ∧ lineThrough p q q = 0 := by
  unfold lineThrough
  grind

theorem lineThrough_nonzero_normal {p q : Point R} (hne : p ≠ q) :
    q.y - p.y ≠ 0 ∨ q.x - p.x ≠ 0 := by
  by_cases hy : q.y - p.y = 0
  · right
    intro hx
    have ex : p.x = q.x := by grind
    have ey : p.y = q.y := by grind
    cases p
    cases q
    simp_all
  · exact Or.inl hy

theorem lineThrough_unique_up_to_scale {p q : Point R} (hne : p ≠ q) (a b c : R)
    (normal : a ≠ 0 ∨ b ≠ 0) (hp : lineValue a b c p = 0) (hq : lineValue a b c q = 0) :
    ∃ k : R, k ≠ 0 ∧ ∀ x, lineValue a b c x = k * lineThrough p q x := by
  let dx := q.x - p.x
  let dy := q.y - p.y
  unfold lineValue at hp hq
  have relation : a * dx + b * dy = 0 := by
    dsimp only [dx, dy]
    grind
  have coefficients : ∃ k : R, a = k * dy ∧ b = -(k * dx) := by
    by_cases hy : dy = 0
    · have hx : dx ≠ 0 := (lineThrough_nonzero_normal hne).resolve_left (by exact not_not_intro hy)
      have hunit := Field.mul_inv_cancel hx
      refine ⟨-b * dx⁻¹, ?_, ?_⟩ <;> grind
    · have hunit := Field.mul_inv_cancel hy
      refine ⟨a * dy⁻¹, ?_, ?_⟩
      · grind
      · have hscaled := congrArg (fun u => u * dy⁻¹) relation
        grind
  obtain ⟨k, ka, kb⟩ := coefficients
  refine ⟨k, ?_, ?_⟩
  · intro hk
    rcases normal with ha | hb
    · exact ha (by grind)
    · exact hb (by grind)
  · intro x
    unfold lineValue lineThrough
    change a * x.x + b * x.y + c = k * (dy * (x.x - p.x) - dx * (x.y - p.y))
    grind

theorem parallel_cut_iff_same_parameter {a b c : Point R} (noncollinear : lineThrough a b c ≠ 0)
    (s t : R) :
    ((along a c t).x - (along a b s).x) * (c.y - b.y) -
      ((along a c t).y - (along a b s).y) * (c.x - b.x) = 0 ↔ s = t := by
  have identity :
      ((along a c t).x - (along a b s).x) * (c.y - b.y) -
        ((along a c t).y - (along a b s).y) * (c.x - b.x) =
      (s - t) * lineThrough a b c := by
    simp only [along, lineThrough]
    grind
  rw [identity]
  grind

theorem squared_length_of_parallel_cut (a b c : Point R) (t : R) :
    distanceSquared (along a b t) (along a c t) = t ^ 2 * distanceSquared b c := by
  simp only [along, distanceSquared]
  grind

private theorem lineValue_along (a b c : R) (p q : Point R) (t : R) :
    lineValue a b c (along p q t) =
      (1 - t) * lineValue a b c p + t * lineValue a b c q := by
  unfold lineValue along
  dsimp
  grind

theorem line_intersection_exists_unique
    (a b c d e f : R) (hdet : a * e - b * d ≠ 0) :
    ∃ p : Point R, lineValue a b c p = 0 ∧ lineValue d e f p = 0 ∧
      ∀ q : Point R, lineValue a b c q = 0 → lineValue d e f q = 0 → q = p := by
  let det := a * e - b * d
  let x := (b * f - c * e) * det⁻¹
  let y := (c * d - a * f) * det⁻¹
  have hunit : (a * e - b * d) * det⁻¹ = 1 := Field.mul_inv_cancel hdet
  refine ⟨⟨x, y⟩, ?_, ?_, ?_⟩
  · change a * x + b * y + c = 0
    dsimp only [x, y]
    grind
  · change d * x + e * y + f = 0
    dsimp only [x, y]
    grind
  · intro ⟨u, v⟩ h₁ h₂
    change a * u + b * v + c = 0 at h₁
    change d * u + e * v + f = 0 at h₂
    have hu : u * (a * e - b * d) = b * f - c * e := by
      have he := congrArg (fun t => t * e) h₁
      have hb := congrArg (fun t => t * b) h₂
      grind
    have hv : v * (a * e - b * d) = c * d - a * f := by
      have hd := congrArg (fun t => t * d) h₁
      have ha := congrArg (fun t => t * a) h₂
      grind
    have hx : u = x := by
      have hux := congrArg (fun t => t * det⁻¹) hu
      change u * (a * e - b * d) * det⁻¹ = x at hux
      grind
    have hy : v = y := by
      have hvy := congrArg (fun t => t * det⁻¹) hv
      change v * (a * e - b * d) * det⁻¹ = y at hvy
      grind
    rw [hx, hy]

section Ordered

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem segment_stays_on_positive_side (a b c : R) (p q : Point R) (t : R)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hp : 0 < lineValue a b c p)
    (hq : 0 < lineValue a b c q) : 0 < lineValue a b c (along p q t) := by
  rw [lineValue_along]
  have h₀ : 0 ≤ (1 - t) * lineValue a b c p :=
    OrderedRing.mul_nonneg (by grind) (by grind)
  by_cases he : t = 0
  · rw [he]
    grind
  · have h₁ := OrderedRing.mul_pos (show 0 < t by grind) hq
    grind

theorem segment_crosses_line (a b c : R) (p q : Point R)
    (hp : 0 < lineValue a b c p) (hq : lineValue a b c q < 0) :
    ∃ t : R, 0 < t ∧ t < 1 ∧ lineValue a b c (along p q t) = 0 := by
  let u := lineValue a b c p
  let v := lineValue a b c q
  have hd : 0 < u - v := by grind
  have hinv : 0 < (u - v)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hd
  have hunit : (u - v) * (u - v)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have ht₀ := OrderedRing.mul_pos hp hinv
  have ht₁ := OrderedRing.mul_lt_mul_of_pos_right (show u < u - v by grind) hinv
  refine ⟨u * (u - v)⁻¹, ht₀, hunit ▸ ht₁, ?_⟩
  rw [lineValue_along]
  change (1 - u * (u - v)⁻¹) * u + u * (u - v)⁻¹ * v = 0
  grind

end Ordered

end

end MathTraverse.CoordinateGeometry
