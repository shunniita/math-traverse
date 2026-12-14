module

public import ModelAngles
public import Mathlib.Geometry.Euclidean.Triangle

@[expose] public section
namespace MathTraverse.CoordinateGeometry

def complexPoint (p : Point ℝ) : ℂ := ⟨p.x, p.y⟩

private theorem complexPoint_injective : Function.Injective complexPoint := by
  intro a b eq
  have x : a.x = b.x := congrArg Complex.re eq
  have y : a.y = b.y := congrArg Complex.im eq
  cases a
  cases b
  simp_all

private theorem norm_complexPoint_sub (a b : Point ℝ) : ‖complexPoint b - complexPoint a‖ = distance a b := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  rfl

theorem modelAngle_eq_euclideanAngle (a o b : Point ℝ) :
    modelAngle a o b = EuclideanGeometry.angle (complexPoint a) (complexPoint o) (complexPoint b) := by
  change modelAngle a o b = InnerProductGeometry.angle (complexPoint a - complexPoint o) (complexPoint b - complexPoint o)
  unfold modelAngle InnerProductGeometry.angle
  rw [norm_complexPoint_sub, norm_complexPoint_sub, Complex.inner]
  congr 2
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, complexPoint, dotAt]
  ring

theorem modelAngle_comm (a o b : Point ℝ) : modelAngle a o b = modelAngle b o a := by
  simp only [modelAngle_eq_euclideanAngle]
  exact EuclideanGeometry.angle_comm _ _ _

theorem complexPoint_along_sub (o a : Point ℝ) (s : ℝ) :
    complexPoint (along o a s) - complexPoint o = s • (complexPoint a - complexPoint o) := by
  apply Complex.ext <;> simp [complexPoint, along, Complex.sub_re, Complex.sub_im]

theorem modelAngle_add_of_along {a b o : Point ℝ} (hoa : o ≠ a) (hob : o ≠ b) {s : ℝ}
    (inside : s ∈ Set.Icc (0 : ℝ) 1) :
    modelAngle a o (along a b s) + modelAngle (along a b s) o b = modelAngle a o b := by
  simp only [modelAngle_eq_euclideanAngle]
  apply EuclideanGeometry.angle_add_of_ne_of_ne (complexPoint_injective.ne hoa) (complexPoint_injective.ne hob)
  have point := complexPoint_along_sub a b s
  rw [sub_eq_iff_eq_add, ← AffineMap.lineMap_apply_module'] at point
  rw [point, wbtw_lineMap_iff]
  exact Or.inr inside

theorem vertical_angles (a o b : Point ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    modelAngle (along o a (-s)) o (along o b (-t)) = modelAngle a o b := by
  simp only [modelAngle_eq_euclideanAngle, EuclideanGeometry.angle, vsub_eq_sub, complexPoint_along_sub, neg_smul,
    InnerProductGeometry.angle_neg_neg]
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hs, InnerProductGeometry.angle_smul_right_of_pos _ _ ht]

theorem triangle_angles_sum {a b c : Point ℝ} (distinct : a ≠ b) :
    modelAngle b a c + modelAngle c b a + modelAngle a c b = Real.pi := by
  rw [modelAngle_eq_euclideanAngle, modelAngle_eq_euclideanAngle, modelAngle_eq_euclideanAngle]
  convert EuclideanGeometry.angle_add_angle_add_angle_eq_pi (complexPoint c)
    (complexPoint_injective.ne distinct) using 1
  rw [EuclideanGeometry.angle_comm (complexPoint c) (complexPoint b) (complexPoint a),
    EuclideanGeometry.angle_comm (complexPoint a) (complexPoint c) (complexPoint b)]
  ring

theorem exterior_angle_eq_sum {a b c : Point ℝ} (distinct : b ≠ c) {t : ℝ} (positive : 0 < t) :
    modelAngle a c (along c b (-t)) = modelAngle b a c + modelAngle c b a := by
  have supplementary := opposite_rays_supplementary b c a t positive
  rw [modelAngle_comm b c a] at supplementary
  linarith [triangle_angles_sum (a := b) (b := c) (c := a) distinct,
    modelAngle_comm c a b, modelAngle_comm a b c]

theorem modelAngle_pos_of_det_ne_zero {a o b : Point ℝ} (noncollinear : determinantAt o a b ≠ 0) :
    0 < modelAngle a o b := by
  have left : o ≠ a := by rintro rfl; exact noncollinear (by simp [determinantAt])
  have right : o ≠ b := by rintro rfl; exact noncollinear (by simp [determinantAt])
  have nonneg : 0 ≤ modelAngle a o b := Real.arccos_nonneg _
  rcases nonneg.eq_or_lt with zero | positive
  · have sine := sin_modelAngle_mul_legs left right
    rw [← zero, Real.sin_zero, zero_mul, eq_comm, abs_eq_zero] at sine
    exact False.elim (noncollinear sine)
  · exact positive

theorem exterior_angle_lt_comparison {a b c : Point ℝ}
    (noncollinear : determinantAt a b c ≠ 0) {t : ℝ} (positive : 0 < t) :
    modelAngle b a c < modelAngle a c (along c b (-t)) ∧
      modelAngle c b a < modelAngle a c (along c b (-t)) := by
  have distinct : b ≠ c := by rintro rfl; exact noncollinear (by unfold determinantAt; ring)
  have rotated : determinantAt b c a = determinantAt a b c := by unfold determinantAt; ring
  rw [exterior_angle_eq_sum distinct positive]
  exact ⟨lt_add_of_pos_right _ (modelAngle_pos_of_det_ne_zero (rotated ▸ noncollinear)),
    lt_add_of_pos_left _ (modelAngle_pos_of_det_ne_zero noncollinear)⟩

private theorem real_pair_eq_zero_of_dot_and_det {x y u v : ℝ} (nonzero : u ^ 2 + v ^ 2 ≠ 0)
    (dot : x * u + y * v = 0) (det : x * v - y * u = 0) : x = 0 ∧ y = 0 := by
  have first : x * (u ^ 2 + v ^ 2) = 0 := by linear_combination u * dot + v * det
  have second : y * (u ^ 2 + v ^ 2) = 0 := by linear_combination v * dot - u * det
  exact ⟨(mul_eq_zero.mp first).resolve_right nonzero, (mul_eq_zero.mp second).resolve_right nonzero⟩

theorem alternate_angles_iff_opposite_directions {a p c q : Point ℝ}
    (alternate : 0 < determinantAt a p c * determinantAt c q a) :
    modelAngle p a c = modelAngle q c a ↔
      ∃ t : ℝ, 0 < t ∧ complexPoint q - complexPoint c = (-t) • (complexPoint p - complexPoint a) := by
  constructor
  · intro equal
    have det₁ : determinantAt a p c ≠ 0 := left_ne_zero_of_mul alternate.ne'
    have det₂ : determinantAt c q a ≠ 0 := right_ne_zero_of_mul alternate.ne'
    have ap : a ≠ p := by rintro rfl; exact det₁ (by simp [determinantAt])
    have cq : c ≠ q := by rintro rfl; exact det₂ (by simp [determinantAt])
    have ac : a ≠ c := by rintro rfl; exact det₁ (by simp [determinantAt])
    let t := distance c q / distance a p
    have pos : 0 < t := div_pos (distance_pos cq) (distance_pos ap)
    have lengths : distance c q = t * distance a p :=
      (div_mul_cancel₀ (distance c q) (distance_pos ap).ne').symm
    have dot : dotAt c q a = t * dotAt a p c := by
      rw [← cos_modelAngle_mul_legs cq ac.symm, ← cos_modelAngle_mul_legs ap ac, ← equal,
        distance_comm c a, lengths]
      ring
    have absDet : |determinantAt c q a| = t * |determinantAt a p c| := by
      rw [← sin_modelAngle_mul_legs cq ac.symm, ← sin_modelAngle_mul_legs ap ac, ← equal,
        distance_comm c a, lengths]
      ring
    have det : determinantAt c q a = t * determinantAt a p c := by
      rcases mul_pos_iff.mp alternate with ⟨aPos, cPos⟩ | ⟨aNeg, cNeg⟩
      · simpa only [abs_of_pos aPos, abs_of_pos cPos] using absDet
      · rw [abs_of_neg aNeg, abs_of_neg cNeg] at absDet
        linarith
    let x := q.x - c.x + t * (p.x - a.x)
    let y := q.y - c.y + t * (p.y - a.y)
    have dotZero : x * (c.x - a.x) + y * (c.y - a.y) = 0 := by
      unfold dotAt at dot
      dsimp only [x, y]
      linear_combination -dot
    have detZero : x * (c.y - a.y) - y * (c.x - a.x) = 0 := by
      unfold determinantAt at det
      dsimp only [x, y]
      linear_combination -det
    have nonzero : (c.x - a.x) ^ 2 + (c.y - a.y) ^ 2 ≠ 0 := by
      change distanceSquared a c ≠ 0
      rw [← distance_sq]
      exact pow_ne_zero _ (distance_pos ac).ne'
    obtain ⟨hx, hy⟩ := real_pair_eq_zero_of_dot_and_det nonzero dotZero detZero
    refine ⟨t, pos, ?_⟩
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul, complexPoint]
      dsimp only [x] at hx
      linarith
    · simp only [Complex.sub_im, Complex.smul_im, smul_eq_mul, complexPoint]
      dsimp only [y] at hy
      linarith
  · rintro ⟨t, pos, ray⟩
    simp only [modelAngle_eq_euclideanAngle, EuclideanGeometry.angle, vsub_eq_sub]
    rw [ray, show complexPoint a - complexPoint c = -(complexPoint c - complexPoint a) by ring,
      neg_smul, InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_smul_left_of_pos _ _ pos]

private theorem ray_factor_of_cross_eq_zero {a p c q : Point ℝ} (ap : a ≠ p)
    (parallel : (p.x - a.x) * (q.y - c.y) - (p.y - a.y) * (q.x - c.x) = 0) :
    ∃ t : ℝ, q.x - c.x = t * (p.x - a.x) ∧ q.y - c.y = t * (p.y - a.y) := by
  by_cases nonzero : p.x - a.x = 0
  · have py : p.y - a.y ≠ 0 := by
      intro eq
      apply ap
      apply complexPoint_injective
      exact Complex.ext (sub_eq_zero.mp nonzero).symm (sub_eq_zero.mp eq).symm
    have qx : q.x - c.x = 0 := by
      rw [nonzero, zero_mul, zero_sub, neg_eq_zero] at parallel
      exact (mul_eq_zero.mp parallel).resolve_left py
    exact ⟨(q.y - c.y) / (p.y - a.y), by rw [nonzero, qx, mul_zero], (div_mul_cancel₀ _ py).symm⟩
  · refine ⟨(q.x - c.x) / (p.x - a.x), (div_mul_cancel₀ _ nonzero).symm, ?_⟩
    field_simp [nonzero]
    linear_combination parallel

theorem cross_eq_zero_of_disjoint {a p c q : Point ℝ}
    (disjoint : ∀ s t : ℝ, along a p s ≠ along c q t) :
    (p.x - a.x) * (q.y - c.y) - (p.y - a.y) * (q.x - c.x) = 0 := by
  let cross := (p.x - a.x) * (q.y - c.y) - (p.y - a.y) * (q.x - c.x)
  change cross = 0
  by_contra notZero
  let s := ((c.x - a.x) * (q.y - c.y) - (c.y - a.y) * (q.x - c.x)) / cross
  let t := ((c.x - a.x) * (p.y - a.y) - (c.y - a.y) * (p.x - a.x)) / cross
  apply disjoint s t
  apply complexPoint_injective
  apply Complex.ext
  · dsimp [complexPoint, along, s, t]
    field_simp [notZero]
    unfold cross
    ring
  · dsimp [complexPoint, along, s, t]
    field_simp [notZero]
    unfold cross
    ring

theorem alternate_angles_iff_parallel {a p c q : Point ℝ}
    (alternate : 0 < determinantAt a p c * determinantAt c q a) :
    modelAngle p a c = modelAngle q c a ↔ ∀ s t : ℝ, along a p s ≠ along c q t := by
  have det : determinantAt a p c ≠ 0 := left_ne_zero_of_mul alternate.ne'
  have ap : a ≠ p := by rintro rfl; exact det (by simp [determinantAt])
  rw [alternate_angles_iff_opposite_directions alternate]
  constructor
  · rintro ⟨r, _, rays⟩ s t same
    have eqx := congrArg Complex.re rays
    have eqy := congrArg Complex.im rays
    simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, complexPoint] at eqx eqy
    have sx := congrArg Point.x same
    have sy := congrArg Point.y same
    change a.x + s * (p.x - a.x) = c.x + t * (q.x - c.x) at sx
    change a.y + s * (p.y - a.y) = c.y + t * (q.y - c.y) at sy
    rw [eqx] at sx
    rw [eqy] at sy
    apply det
    unfold determinantAt
    linear_combination (p.y - a.y) * sx - (p.x - a.x) * sy
  · intro disjoint
    obtain ⟨t, eqx, eqy⟩ := ray_factor_of_cross_eq_zero ap (cross_eq_zero_of_disjoint disjoint)
    have determinant : determinantAt c q a = -t * determinantAt a p c := by
      unfold determinantAt
      rw [eqx, eqy]
      ring
    rw [determinant, mul_left_comm, ← sq] at alternate
    have negative : 0 < -t := pos_of_mul_pos_left alternate (sq_nonneg _)
    refine ⟨-t, negative, ?_⟩
    apply Complex.ext
    · simpa only [Complex.sub_re, Complex.smul_re, smul_eq_mul, neg_neg, complexPoint] using eqx
    · simpa only [Complex.sub_im, Complex.smul_im, smul_eq_mul, neg_neg, complexPoint] using eqy

theorem parallel_or_coincident_of_parallel {a p b q c r : Point ℝ} (ap : a ≠ p) (bq : b ≠ q) (cr : c ≠ r)
    (first : ∀ s t : ℝ, along a p s ≠ along b q t) (second : ∀ s t : ℝ, along b q s ≠ along c r t) :
    (∀ s t : ℝ, along a p s ≠ along c r t) ∨ Set.range (along a p) = Set.range (along c r) := by
  classical
  by_cases disjoint : ∀ s t : ℝ, along a p s ≠ along c r t
  · exact Or.inl disjoint
  right
  push Not at disjoint
  obtain ⟨s₀, t₀, meet⟩ := disjoint
  obtain ⟨u, ux, uy⟩ := ray_factor_of_cross_eq_zero ap (cross_eq_zero_of_disjoint first)
  obtain ⟨v, vx, vy⟩ := ray_factor_of_cross_eq_zero bq (cross_eq_zero_of_disjoint second)
  let k := v * u
  have rx : r.x - c.x = k * (p.x - a.x) := by rw [vx, ux]; unfold k; ring
  have ry : r.y - c.y = k * (p.y - a.y) := by rw [vy, uy]; unfold k; ring
  have kNonzero : k ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at rx ry
    apply cr
    exact complexPoint_injective (Complex.ext (sub_eq_zero.mp rx).symm (sub_eq_zero.mp ry).symm)
  have same (t : ℝ) : along a p (s₀ + (t - t₀) * k) = along c r t := by
    apply complexPoint_injective
    apply Complex.ext
    · have x := congrArg Point.x meet
      change a.x + s₀ * (p.x - a.x) = c.x + t₀ * (r.x - c.x) at x
      change a.x + (s₀ + (t - t₀) * k) * (p.x - a.x) = c.x + t * (r.x - c.x)
      rw [rx] at x ⊢
      linear_combination x
    · have y := congrArg Point.y meet
      change a.y + s₀ * (p.y - a.y) = c.y + t₀ * (r.y - c.y) at y
      change a.y + (s₀ + (t - t₀) * k) * (p.y - a.y) = c.y + t * (r.y - c.y)
      rw [ry] at y ⊢
      linear_combination y
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨t₀ + (s - s₀) / k, ?_⟩
    rw [← same, add_sub_cancel_left, div_mul_cancel₀ _ kNonzero, show s₀ + (s - s₀) = s by ring]
  · rintro ⟨t, rfl⟩
    exact ⟨_, same t⟩

theorem parallel_through_external_point {a p c : Point ℝ} (external : determinantAt a p c ≠ 0) :
    ∃ q : Point ℝ, c ≠ q ∧ (∀ s t : ℝ, along a p s ≠ along c q t) ∧
      ∀ r : Point ℝ, c ≠ r → (∀ s t : ℝ, along a p s ≠ along c r t) →
        Set.range (along c r) = Set.range (along c q) := by
  let q : Point ℝ := ⟨c.x - (p.x - a.x), c.y - (p.y - a.y)⟩
  have determinant : determinantAt c q a = determinantAt a p c := by unfold determinantAt q; ring
  have cq : c ≠ q := by
    intro eq
    rw [← eq] at determinant
    apply external
    rw [← determinant]
    simp [determinantAt]
  have ap : a ≠ p := by rintro rfl; exact external (by simp [determinantAt])
  have sides : 0 < determinantAt a p c * determinantAt c q a := by
    rw [determinant, ← sq]
    exact sq_pos_of_ne_zero external
  have ray : complexPoint q - complexPoint c = (-(1 : ℝ)) • (complexPoint p - complexPoint a) := by
    apply Complex.ext <;> simp [complexPoint, q, Complex.sub_re, Complex.sub_im]
  have equal := (alternate_angles_iff_opposite_directions sides).mpr ⟨1, zero_lt_one, ray⟩
  have disjoint := (alternate_angles_iff_parallel sides).mp equal
  refine ⟨q, cq, disjoint, fun r cr second => ?_⟩
  rcases parallel_or_coincident_of_parallel cr ap cq (fun s t => (second t s).symm) disjoint with separate | equal
  · have both : ∀ p : Point ℝ, along c p 0 = c := fun p => by cases c; simp [along]
    exact False.elim (separate 0 0 ((both r).trans (both q).symm))
  · exact equal

end MathTraverse.CoordinateGeometry
