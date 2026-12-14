module

public import ParallelAngles

@[expose] public section
namespace MathTraverse.CoordinateGeometry

theorem triangle_vertices_distinct {a b c : Point ℝ} (noncollinear : determinantAt a b c ≠ 0) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact noncollinear (by simp [determinantAt])
  · rintro rfl; exact noncollinear (by unfold determinantAt; ring)
  · rintro rfl; exact noncollinear (by simp [determinantAt])

private theorem sine_angle_ne_zero {a b c : Point ℝ} (noncollinear : determinantAt a b c ≠ 0) :
    Real.sin (modelAngle b a c) ≠ 0 := by
  obtain ⟨ab, _, ac⟩ := triangle_vertices_distinct noncollinear
  have sin := sin_modelAngle_mul_legs ab ac
  intro zero
  rw [zero, zero_mul, eq_comm, abs_eq_zero] at sin
  exact noncollinear sin

theorem sss_angle_congruence {a b c a' b' c' : Point ℝ}
    (ab : distance a b = distance a' b') (bc : distance b c = distance b' c') (ac : distance a c = distance a' c') :
    modelAngle b a c = modelAngle b' a' c' ∧ modelAngle c b a = modelAngle c' b' a' ∧
      modelAngle a c b = modelAngle a' c' b' := by
  have ba : distance b a = distance b' a' := by simpa only [distance_comm b a, distance_comm b' a'] using ab
  have cb : distance c b = distance c' b' := by simpa only [distance_comm c b, distance_comm c' b'] using bc
  have ca : distance c a = distance c' a' := by simpa only [distance_comm c a, distance_comm c' a'] using ac
  exact ⟨modelAngle_eq_of_sides ab ac bc, modelAngle_eq_of_sides bc ba ca, modelAngle_eq_of_sides ca cb ab⟩

theorem aa_similarity {a b c a' b' c' : Point ℝ}
    (noncollinear : determinantAt a b c ≠ 0) (noncollinear' : determinantAt a' b' c' ≠ 0)
    (angleA : modelAngle b a c = modelAngle b' a' c') (angleB : modelAngle c b a = modelAngle c' b' a') :
    ∃ k : ℝ, 0 < k ∧ distance a b = k * distance a' b' ∧ distance b c = k * distance b' c' ∧
      distance a c = k * distance a' c' ∧ modelAngle a c b = modelAngle a' c' b' := by
  obtain ⟨ab, bc, ac⟩ := triangle_vertices_distinct noncollinear
  obtain ⟨ab', bc', ac'⟩ := triangle_vertices_distinct noncollinear'
  have angleC : modelAngle a c b = modelAngle a' c' b' := by
    linarith [triangle_angles_sum (c := c) ab, triangle_angles_sum (c := c') ab']
  let k := distance b c / distance b' c'
  have scaledBC : distance b c = k * distance b' c' := (div_mul_cancel₀ _ (distance_pos bc').ne').symm
  have sinA := sine_rule_cross ab ac bc
  have sinA' := sine_rule_cross ab' ac' bc'
  rw [modelAngle_comm a b c, angleA, angleB, scaledBC] at sinA
  rw [modelAngle_comm a' b' c'] at sinA'
  have acProduct : Real.sin (modelAngle b' a' c') * (distance a c - k * distance a' c') = 0 := by
    linear_combination sinA - k * sinA'
  have scaledAC : distance a c = k * distance a' c' :=
    sub_eq_zero.mp ((mul_eq_zero.mp acProduct).resolve_left (sine_angle_ne_zero noncollinear'))
  have sinB := sine_rule_cross bc ab.symm ac.symm
  have sinB' := sine_rule_cross bc' ab'.symm ac'.symm
  rw [modelAngle_comm b c a, angleB, angleC, distance_comm b a, distance_comm c a, scaledAC] at sinB
  rw [modelAngle_comm b' c' a', distance_comm b' a', distance_comm c' a'] at sinB'
  have abProduct : Real.sin (modelAngle c' b' a') * (distance a b - k * distance a' b') = 0 := by
    linear_combination sinB - k * sinB'
  have cyclic : determinantAt b' c' a' = determinantAt a' b' c' := by unfold determinantAt; ring
  have scaledAB : distance a b = k * distance a' b' :=
    sub_eq_zero.mp ((mul_eq_zero.mp abProduct).resolve_left (sine_angle_ne_zero (cyclic ▸ noncollinear')))
  exact ⟨k, div_pos (distance_pos bc) (distance_pos bc'), scaledAB, scaledBC, scaledAC, angleC⟩

theorem asa_congruence {a b c a' b' c' : Point ℝ}
    (noncollinear : determinantAt a b c ≠ 0) (noncollinear' : determinantAt a' b' c' ≠ 0)
    (angleA : modelAngle b a c = modelAngle b' a' c') (base : distance a b = distance a' b')
    (angleB : modelAngle c b a = modelAngle c' b' a') :
    distance b c = distance b' c' ∧ distance a c = distance a' c' ∧ modelAngle a c b = modelAngle a' c' b' := by
  obtain ⟨k, _, hbase, bc, ac, angleC⟩ := aa_similarity noncollinear noncollinear' angleA angleB
  have ab' := (triangle_vertices_distinct noncollinear').1
  rw [base] at hbase
  have one : 1 = k := by
    apply mul_right_cancel₀ (distance_pos ab').ne'
    simpa only [one_mul] using hbase
  rw [← one, one_mul] at bc ac
  exact ⟨bc, ac, angleC⟩

theorem distance_same_homothety (a b c : Point ℝ) {s : ℝ} (nonnegative : 0 ≤ s) :
    distance (along a b s) (along a c s) = s * distance b c := by
  have square : distanceSquared (along a b s) (along a c s) = s ^ 2 * distanceSquared b c := by
    unfold distanceSquared along
    ring
  rw [← distance_sq, ← distance_sq, ← mul_pow] at square
  have equality := congrArg Real.sqrt square
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (distance_nonneg _ _),
    abs_of_nonneg (mul_nonneg nonnegative (distance_nonneg b c))] at equality
  exact equality

private theorem complex_difference_homothety (o a b : Point ℝ) (s : ℝ) :
    complexPoint (along o a s) - complexPoint (along o b s) = s • (complexPoint a - complexPoint b) := by
  calc
    _ = (complexPoint (along o a s) - complexPoint o) - (complexPoint (along o b s) - complexPoint o) := by ring
    _ = _ := by
      rw [complexPoint_along_sub, complexPoint_along_sub, ← smul_sub]
      congr 1
      ring

theorem modelAngle_same_homothety (o a b c : Point ℝ) {s : ℝ} (nonzero : s ≠ 0) :
    modelAngle (along o a s) (along o b s) (along o c s) = modelAngle a b c := by
  simp only [modelAngle_eq_euclideanAngle, EuclideanGeometry.angle, vsub_eq_sub, complex_difference_homothety]
  exact InnerProductGeometry.angle_smul_smul nonzero _ _

theorem sas_similarity {a b c a' b' c' : Point ℝ} (noncollinear' : determinantAt a' b' c' ≠ 0)
    {k : ℝ} (positive : 0 < k) (ab : distance a' b' = k * distance a b) (ac : distance a' c' = k * distance a c)
    (angleA : modelAngle b a c = modelAngle b' a' c') :
    distance b' c' = k * distance b c ∧ modelAngle c b a = modelAngle c' b' a' ∧ modelAngle a c b = modelAngle a' c' b' := by
  have distinct' := triangle_vertices_distinct noncollinear'
  let A := along a a k
  let B := along a b k
  let C := along a c k
  have abEq : distance A B = distance a' b' := (distance_same_homothety a a b positive.le).trans ab.symm
  have acEq : distance A C = distance a' c' := (distance_same_homothety a a c positive.le).trans ac.symm
  have AB : A ≠ B := fun eq => (distance_pos distinct'.1).ne' (abEq.symm.trans ((distance_eq_zero _ _).mpr eq))
  have AC : A ≠ C := fun eq => (distance_pos distinct'.2.2).ne' (acEq.symm.trans ((distance_eq_zero _ _).mpr eq))
  have included : modelAngle B A C = modelAngle b' a' c' :=
    (modelAngle_same_homothety a b a c positive.ne').trans angleA
  obtain ⟨bcEq, angleB, angleC⟩ := sas_congruence AB AC distinct'.1 distinct'.2.2 abEq acEq included
  rw [modelAngle_comm A B C, modelAngle_comm a' b' c'] at angleB
  exact ⟨bcEq.symm.trans (distance_same_homothety a b c positive.le),
    (modelAngle_same_homothety a c b a positive.ne').symm.trans angleB,
    (modelAngle_same_homothety a a c b positive.ne').symm.trans angleC⟩

theorem sss_similarity {a b c a' b' c' : Point ℝ} {k : ℝ} (positive : 0 < k)
    (ab : distance a' b' = k * distance a b) (bc : distance b' c' = k * distance b c)
    (ac : distance a' c' = k * distance a c) :
    modelAngle b a c = modelAngle b' a' c' ∧ modelAngle c b a = modelAngle c' b' a' ∧
      modelAngle a c b = modelAngle a' c' b' := by
  have first := (distance_same_homothety a a b positive.le).trans ab.symm
  have second := (distance_same_homothety a b c positive.le).trans bc.symm
  have third := (distance_same_homothety a a c positive.le).trans ac.symm
  simpa only [modelAngle_same_homothety _ _ _ _ positive.ne'] using sss_angle_congruence first second third

theorem isosceles_base_angles {a b c : Point ℝ} (noncollinear : determinantAt a b c ≠ 0) :
    distance a b = distance a c ↔ modelAngle c b a = modelAngle a c b := by
  constructor
  · intro equal
    have reverse : distance c b = distance b c := distance_comm _ _
    have angles := sss_angle_congruence (a := a) (b := b) (c := c) (a' := a) (b' := c) (c' := b)
      equal reverse.symm equal.symm
    exact angles.2.1.trans (modelAngle_comm b c a)
  · intro equal
    obtain ⟨ab, bc, ac⟩ := triangle_vertices_distinct noncollinear
    have sin := sine_rule_cross bc ab.symm ac.symm
    rw [modelAngle_comm b c a, equal, distance_comm b a, distance_comm c a] at sin
    have cyclic : determinantAt c a b = determinantAt a b c := by unfold determinantAt; ring
    exact mul_left_cancel₀ (sine_angle_ne_zero (cyclic ▸ noncollinear)) sin

theorem parallel_intercepts_iff_same_parameter {a b c : Point ℝ} (noncollinear : determinantAt a b c ≠ 0)
    {s t : ℝ} (inside : s < 1) :
    (∀ u v : ℝ, along b c u ≠ along (along a b s) (along a c t) v) ↔ s = t := by
  constructor
  · intro disjoint
    have zero := cross_eq_zero_of_disjoint disjoint
    have cross : (s - t) * determinantAt a b c = 0 := by
      unfold determinantAt
      simp only [along] at zero
      linear_combination zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp cross).resolve_right noncollinear)
  · rintro rfl u v same
    have line : determinantAt b c (along b c u) = 0 := by unfold determinantAt along; ring
    have displaced : determinantAt b c (along (along a b s) (along a c s) v) =
        (1 - s) * determinantAt a b c := by unfold determinantAt along; ring
    rw [same, displaced] at line
    exact (mul_ne_zero (sub_ne_zero.mpr inside.ne') noncollinear) line

theorem midpoint_connection {a b c : Point ℝ} (noncollinear : determinantAt a b c ≠ 0) :
    (∀ u v : ℝ, along b c u ≠ along (along a b (1 / 2)) (along a c (1 / 2)) v) ∧
    distance (along a b (1 / 2)) (along a c (1 / 2)) = distance b c / 2 := by
  constructor
  · exact (parallel_intercepts_iff_same_parameter noncollinear (by norm_num)).mpr rfl
  · rw [distance_same_homothety a b c (by norm_num)]
    ring

theorem menelaus {a b c : Point ℝ} (noncollinear : determinantAt a b c ≠ 0)
    {s t u : ℝ} (hs : s ≠ 1) (ht : t ≠ 1) (hu : u ≠ 1) :
    determinantAt (along b c s) (along c a t) (along a b u) = 0 ↔
      (s / (1 - s)) * (t / (1 - t)) * (u / (1 - u)) = -1 := by
  have identity : determinantAt (along b c s) (along c a t) (along a b u) =
      (s * t * u + (1 - s) * (1 - t) * (1 - u)) * determinantAt a b c := by
    unfold determinantAt along
    ring
  rw [identity, mul_eq_zero, or_iff_left noncollinear]
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hs.symm) (sub_ne_zero.mpr ht.symm)) (sub_ne_zero.mpr hu.symm))]
  constructor <;> intro h <;> linarith only [h]

private theorem side_ratio_eq_abs (a b : Point ℝ) (distinct : a ≠ b) (s : ℝ) :
    distance a (along a b s) / distance (along a b s) b = |s / (1 - s)| := by
  have start : along a b 0 = a := by cases a; simp [along]
  have finish : along a b 1 = b := by cases b; simp [along]
  have first : distance a (along a b s) = |s| * distance a b := by
    simpa only [start, sub_zero] using distance_along_line a b 0 s
  have last : distance (along a b s) b = |1 - s| * distance a b := by
    simpa only [finish] using distance_along_line a b s 1
  rw [first, last, abs_div, mul_div_mul_right _ _ (distance_pos distinct).ne']

theorem menelaus_distances {a b c : Point ℝ} (noncollinear : determinantAt a b c ≠ 0)
    {s t u : ℝ} (hs : s ≠ 1) (ht : t ≠ 1) (hu : u ≠ 1)
    (line : determinantAt (along b c s) (along c a t) (along a b u) = 0) :
    (distance b (along b c s) / distance (along b c s) c) *
      (distance c (along c a t) / distance (along c a t) a) *
      (distance a (along a b u) / distance (along a b u) b) = 1 := by
  obtain ⟨ab, bc, ac⟩ := triangle_vertices_distinct noncollinear
  rw [side_ratio_eq_abs b c bc, side_ratio_eq_abs c a ac.symm, side_ratio_eq_abs a b ab,
    ← abs_mul, ← abs_mul, (menelaus noncollinear hs ht hu).mp line, abs_neg, abs_one]

private theorem cevian_determinant (a b c p : Point ℝ) (s : ℝ) :
    determinantAt a (along b c s) p = (1 - s) * determinantAt p a b - s * determinantAt p c a := by
  unfold determinantAt along
  ring

theorem ceva_at_point {a b c p : Point ℝ} {s t u : ℝ} (hs : s < 1) (ht : t < 1) (hu : u < 1)
    (wa : determinantAt p b c ≠ 0) (wb : determinantAt p c a ≠ 0) (wc : determinantAt p a b ≠ 0)
    (first : determinantAt a (along b c s) p = 0) (second : determinantAt b (along c a t) p = 0)
    (third : determinantAt c (along a b u) p = 0) :
    (s / (1 - s)) * (t / (1 - t)) * (u / (1 - u)) = 1 := by
  rw [cevian_determinant] at first second third
  have ds : s * determinantAt p c a = (1 - s) * determinantAt p a b := (sub_eq_zero.mp first).symm
  have dt : t * determinantAt p a b = (1 - t) * determinantAt p b c := (sub_eq_zero.mp second).symm
  have du : u * determinantAt p b c = (1 - u) * determinantAt p c a := (sub_eq_zero.mp third).symm
  let weight := determinantAt p c a * determinantAt p a b * determinantAt p b c
  have balance : (s * t * u) * weight = ((1 - s) * (1 - t) * (1 - u)) * weight := by
    calc
      _ = (s * determinantAt p c a) * (t * determinantAt p a b) * (u * determinantAt p b c) := by unfold weight; ring
      _ = _ := by rw [ds, dt, du]; unfold weight; ring
  have eq := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero wb wc) wa) balance
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_iff (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hs.ne') (sub_ne_zero.mpr ht.ne')) (sub_ne_zero.mpr hu.ne')), one_mul]
  exact eq

theorem ceva_distances {a b c p : Point ℝ} (noncollinear : determinantAt a b c ≠ 0)
    {s t u : ℝ} (hs : s < 1) (ht : t < 1) (hu : u < 1)
    (wa : determinantAt p b c ≠ 0) (wb : determinantAt p c a ≠ 0) (wc : determinantAt p a b ≠ 0)
    (first : determinantAt a (along b c s) p = 0) (second : determinantAt b (along c a t) p = 0)
    (third : determinantAt c (along a b u) p = 0) :
    (distance b (along b c s) / distance (along b c s) c) *
      (distance c (along c a t) / distance (along c a t) a) *
      (distance a (along a b u) / distance (along a b u) b) = 1 := by
  obtain ⟨ab, bc, ac⟩ := triangle_vertices_distinct noncollinear
  rw [side_ratio_eq_abs b c bc, side_ratio_eq_abs c a ac.symm, side_ratio_eq_abs a b ab,
    ← abs_mul, ← abs_mul, ceva_at_point hs ht hu wa wb wc first second third, abs_one]

theorem ceva_converse {a b c : Point ℝ} (noncollinear : determinantAt a b c ≠ 0)
    {s t u : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (product : (s / (1 - s)) * (t / (1 - t)) * (u / (1 - u)) = 1) :
    ∃ p : Point ℝ, (0 < determinantAt p b c * determinantAt a b c ∧
      0 < determinantAt p c a * determinantAt a b c ∧ 0 < determinantAt p a b * determinantAt a b c) ∧
      determinantAt a (along b c s) p = 0 ∧ determinantAt b (along c a t) p = 0 ∧
      determinantAt c (along a b u) p = 0 := by
  let γ := s / (1 - s)
  let α := γ * (t / (1 - t))
  let scale := α + 1 + γ
  have gammaPos : 0 < γ := div_pos hs.1 (sub_pos.mpr hs.2)
  have alphaPos : 0 < α := mul_pos gammaPos (div_pos ht.1 (sub_pos.mpr ht.2))
  have scalePos : 0 < scale := by dsimp only [scale]; positivity
  let p : Point ℝ := ⟨(α * a.x + b.x + γ * c.x) / scale, (α * a.y + b.y + γ * c.y) / scale⟩
  have wa : determinantAt p b c = (α / scale) * determinantAt a b c := by
    unfold determinantAt p
    field_simp [scalePos.ne']
    unfold scale
    ring
  have wb : determinantAt p c a = (1 / scale) * determinantAt a b c := by
    unfold determinantAt p
    field_simp [scalePos.ne']
    unfold scale
    ring
  have wc : determinantAt p a b = (γ / scale) * determinantAt a b c := by
    unfold determinantAt p
    field_simp [scalePos.ne']
    unfold scale
    ring
  have weightPos {d v : ℝ} (pos : 0 < d) (size : v = (d / scale) * determinantAt a b c) :
      0 < v * determinantAt a b c := by
    rw [size, mul_assoc, ← sq]
    exact mul_pos (div_pos pos scalePos) (sq_pos_of_ne_zero noncollinear)
  have balanceS : (1 - s) * γ = s := mul_div_cancel₀ _ (sub_ne_zero.mpr hs.2.ne')
  have balanceT : (1 - t) * α = t * γ := by
    dsimp only [α]
    rw [mul_left_comm, mul_div_cancel₀ _ (sub_ne_zero.mpr ht.2.ne'), mul_comm]
  have balanceU : u * α = 1 - u := by
    change α * (u / (1 - u)) = 1 at product
    rw [← mul_div_assoc, div_eq_iff (sub_ne_zero.mpr hu.2.ne'), one_mul, mul_comm] at product
    exact product
  refine ⟨p, ⟨weightPos alphaPos wa, weightPos zero_lt_one wb, weightPos gammaPos wc⟩, ?_, ?_, ?_⟩
  · rw [cevian_determinant, wc, wb]
    field_simp [scalePos.ne']
    linear_combination determinantAt a b c * balanceS
  · rw [cevian_determinant, wa, wc]
    field_simp [scalePos.ne']
    linear_combination determinantAt a b c * balanceT
  · rw [cevian_determinant, wb, wa]
    field_simp [scalePos.ne']
    linear_combination -determinantAt a b c * balanceU

end MathTraverse.CoordinateGeometry
