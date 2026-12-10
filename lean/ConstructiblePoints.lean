module

public import GeometricConstructions

@[expose] public section
namespace MathTraverse.ConstructiblePoints

open IntermediateField GeometricConstructions

abbrev Point := ℝ × ℝ

def CoordinatesIn (F : IntermediateField ℚ ℝ) (p : Point) : Prop := p.1 ∈ F ∧ p.2 ∈ F

def squaredDistance (p q : Point) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

structure Line where
  a : ℝ
  b : ℝ
  c : ℝ

def Line.through (p q : Point) : Line :=
  ⟨q.2 - p.2, p.1 - q.1, (q.2 - p.2) * p.1 + (p.1 - q.1) * p.2⟩

def Line.on (l : Line) (p : Point) : Prop := l.a * p.1 + l.b * p.2 = l.c

def Line.det (l m : Line) : ℝ := l.a * m.b - m.a * l.b

private def Line.coefficientsIn (l : Line) (F : IntermediateField ℚ ℝ) : Prop :=
  l.a ∈ F ∧ l.b ∈ F ∧ l.c ∈ F

private theorem through_coefficients {F : IntermediateField ℚ ℝ} {p q : Point}
    (hp : CoordinatesIn F p) (hq : CoordinatesIn F q) : (Line.through p q).coefficientsIn F :=
  ⟨sub_mem hq.2 hp.2, sub_mem hp.1 hq.1,
    add_mem (mul_mem (sub_mem hq.2 hp.2) hp.1) (mul_mem (sub_mem hp.1 hq.1) hp.2)⟩

private theorem through_normal_nonzero {p q : Point} (hne : p ≠ q) :
    (Line.through p q).a ≠ 0 ∨ (Line.through p q).b ≠ 0 := by
  dsimp [Line.through]
  by_contra! hz
  exact hne (Prod.ext (sub_eq_zero.mp hz.2) (sub_eq_zero.mp hz.1).symm)

private theorem squaredDistance_mem {F : IntermediateField ℚ ℝ} {p q : Point}
    (hp : CoordinatesIn F p) (hq : CoordinatesIn F q) : squaredDistance p q ∈ F :=
  add_mem (pow_mem (sub_mem hp.1 hq.1) _) (pow_mem (sub_mem hp.2 hq.2) _)

private theorem two_line_intersection_mem {F : IntermediateField ℚ ℝ} {l m : Line} {p : Point}
    (hl : l.coefficientsIn F) (hm : m.coefficientsIn F) (transverse : l.det m ≠ 0)
    (onL : l.on p) (onM : m.on p) : CoordinatesIn F p := by
  have detMem : l.det m ∈ F := sub_mem (mul_mem hl.1 hm.2.1) (mul_mem hm.1 hl.2.1)
  dsimp [Line.on] at onL onM
  constructor
  · have formula : p.1 = (l.c * m.b - m.c * l.b) / l.det m := by
      apply (eq_div_iff transverse).mpr
      unfold Line.det
      linear_combination m.b * onL - l.b * onM
    rw [formula]
    exact div_mem (sub_mem (mul_mem hl.2.2 hm.2.1) (mul_mem hm.2.2 hl.2.1)) detMem
  · have formula : p.2 = (l.a * m.c - m.a * l.c) / l.det m := by
      apply (eq_div_iff transverse).mpr
      unfold Line.det
      linear_combination l.a * onM - m.a * onL
    rw [formula]
    exact div_mem (sub_mem (mul_mem hl.1 hm.2.2) (mul_mem hm.1 hl.2.2)) detMem

private theorem line_circle_intersection_extension {F : IntermediateField ℚ ℝ} {l : Line}
    {o p : Point} {r : ℝ} {k : ℕ} (rank : Module.finrank ℚ F = 2 ^ k)
    (hl : l.coefficientsIn F) (normal : l.a ≠ 0 ∨ l.b ≠ 0) (ho : CoordinatesIn F o) (hr : r ∈ F)
    (onL : l.on p) (onCircle : squaredDistance p o = r) :
    ∃ G : IntermediateField ℚ ℝ, F ≤ G ∧ (∃ j : ℕ, Module.finrank ℚ G = 2 ^ j) ∧ CoordinatesIn G p := by
  let n := l.a ^ 2 + l.b ^ 2
  let d := l.c - l.a * o.1 - l.b * o.2
  let t := -l.b * (p.1 - o.1) + l.a * (p.2 - o.2)
  have nMem : n ∈ F := add_mem (pow_mem hl.1 2) (pow_mem hl.2.1 2)
  have dMem : d ∈ F := sub_mem (sub_mem hl.2.2 (mul_mem hl.1 ho.1)) (mul_mem hl.2.1 ho.2)
  have nNonzero : n ≠ 0 := by
    rcases normal with ha | hb
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg l.b))
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg l.a) (sq_pos_of_ne_zero hb))
  have distance : l.a * (p.1 - o.1) + l.b * (p.2 - o.2) = d := by
    dsimp [d]
    exact (by dsimp [Line.on] at onL; linear_combination onL)
  have square : t ^ 2 = n * r - d ^ 2 := by
    dsimp [n, t]
    unfold squaredDistance at onCircle
    linear_combination
      (l.a ^ 2 + l.b ^ 2) * onCircle - (l.a * (p.1 - o.1) + l.b * (p.2 - o.2) + d) * distance
  have squareMem : t ^ 2 ∈ F := by
    rw [square]
    exact sub_mem (mul_mem nMem hr) (pow_mem dMem 2)
  let G := (F⟮t⟯).restrictScalars ℚ
  have inclusion : F ≤ G := fun x hx => IntermediateField.algebraMap_mem F⟮t⟯ (⟨x, hx⟩ : F)
  have tMem : t ∈ G := mem_adjoin_simple_self F t
  have xFormula : p.1 = o.1 + (l.a * d - l.b * t) / n := by
    apply (sub_eq_iff_eq_add'.mp ?_)
    apply (eq_div_iff nNonzero).mpr
    dsimp [n, t]
    linear_combination l.a * distance
  have yFormula : p.2 = o.2 + (l.b * d + l.a * t) / n := by
    apply (sub_eq_iff_eq_add'.mp ?_)
    apply (eq_div_iff nNonzero).mpr
    dsimp [n, t]
    linear_combination l.b * distance
  refine ⟨G, inclusion, adjoining_square_root_preserves_power_of_two_degree F squareMem rank, ?_, ?_⟩
  · rw [xFormula]
    exact add_mem (inclusion ho.1) (div_mem
      (sub_mem (mul_mem (inclusion hl.1) (inclusion dMem)) (mul_mem (inclusion hl.2.1) tMem)) (inclusion nMem))
  · rw [yFormula]
    exact add_mem (inclusion ho.2) (div_mem
      (add_mem (mul_mem (inclusion hl.2.1) (inclusion dMem)) (mul_mem (inclusion hl.1) tMem)) (inclusion nMem))

private theorem two_circle_intersection_extension {F : IntermediateField ℚ ℝ} {o q p : Point}
    {r s : ℝ} {k : ℕ} (rank : Module.finrank ℚ F = 2 ^ k) (separate : o ≠ q)
    (ho : CoordinatesIn F o) (hq : CoordinatesIn F q) (hr : r ∈ F) (hs : s ∈ F)
    (first : squaredDistance p o = r) (second : squaredDistance p q = s) :
    ∃ G : IntermediateField ℚ ℝ, F ≤ G ∧ (∃ j : ℕ, Module.finrank ℚ G = 2 ^ j) ∧ CoordinatesIn G p := by
  let l : Line := ⟨2 * (q.1 - o.1), 2 * (q.2 - o.2), r - s - squaredDistance o (0, 0) + squaredDistance q (0, 0)⟩
  have zero : CoordinatesIn F (0, 0) := ⟨zero_mem _, zero_mem _⟩
  have coefficients : l.coefficientsIn F := by
    refine ⟨mul_mem (by norm_num) (sub_mem hq.1 ho.1), mul_mem (by norm_num) (sub_mem hq.2 ho.2), ?_⟩
    exact add_mem (sub_mem (sub_mem hr hs) (squaredDistance_mem ho zero)) (squaredDistance_mem hq zero)
  have normal : l.a ≠ 0 ∨ l.b ≠ 0 := by
    by_contra! h
    have eqX : q.1 = o.1 := sub_eq_zero.mp ((mul_eq_zero.mp h.1).resolve_left (by norm_num))
    have eqY : q.2 = o.2 := sub_eq_zero.mp ((mul_eq_zero.mp h.2).resolve_left (by norm_num))
    exact separate (Prod.ext eqX.symm eqY.symm)
  have onL : l.on p := by
    dsimp [Line.on, l, squaredDistance]
    unfold squaredDistance at first second
    linear_combination first - second
  exact line_circle_intersection_extension rank coefficients normal ho hr onL first

inductive Constructed : List Point → Prop where
  | rational (points : List (ℚ × ℚ)) : Constructed (points.map fun p => ((p.1 : ℝ), (p.2 : ℝ)))
  | lineLine {known : List Point} {a b c d p : Point} (previous : Constructed known)
      (ha : a ∈ known) (hb : b ∈ known) (hc : c ∈ known) (hd : d ∈ known)
      (transverse : (Line.through a b).det (Line.through c d) ≠ 0)
      (first : (Line.through a b).on p) (second : (Line.through c d).on p) : Constructed (p :: known)
  | lineCircle {known : List Point} {a b o u v p : Point} (previous : Constructed known)
      (ha : a ∈ known) (hb : b ∈ known) (ho : o ∈ known) (hu : u ∈ known) (hv : v ∈ known)
      (distinct : a ≠ b) (onLine : (Line.through a b).on p)
      (onCircle : squaredDistance p o = squaredDistance u v) : Constructed (p :: known)
  | circleCircle {known : List Point} {o q u v w z p : Point} (previous : Constructed known)
      (ho : o ∈ known) (hq : q ∈ known) (hu : u ∈ known) (hv : v ∈ known) (hw : w ∈ known) (hz : z ∈ known)
      (distinct : o ≠ q) (first : squaredDistance p o = squaredDistance u v)
      (second : squaredDistance p q = squaredDistance w z) : Constructed (p :: known)

theorem constructed_points_share_power_of_two_field {known : List Point} (construction : Constructed known) :
    ∃ (F : IntermediateField ℚ ℝ) (k : ℕ), Module.finrank ℚ F = 2 ^ k ∧ ∀ p ∈ known, CoordinatesIn F p := by
  induction construction with
  | rational points =>
      refine ⟨⊥, 0, by simp [IntermediateField.finrank_bot], ?_⟩
      intro p member
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp member
      exact ⟨IntermediateField.algebraMap_mem _ q.1, IntermediateField.algebraMap_mem _ q.2⟩
  | lineLine _ ha hb hc hd transverse first second ih =>
      obtain ⟨F, k, rank, all⟩ := ih
      have point := two_line_intersection_mem (through_coefficients (all _ ha) (all _ hb))
        (through_coefficients (all _ hc) (all _ hd)) transverse first second
      exact ⟨F, k, rank, fun p hp => (List.mem_cons.mp hp).elim (fun eq => eq.symm ▸ point) (all p)⟩
  | lineCircle _ ha hb ho hu hv distinct onLine onCircle ih =>
      obtain ⟨F, _, rank, all⟩ := ih
      obtain ⟨G, inclusion, ⟨j, newRank⟩, point⟩ := line_circle_intersection_extension rank
        (through_coefficients (all _ ha) (all _ hb)) (through_normal_nonzero distinct)
        (all _ ho) (squaredDistance_mem (all _ hu) (all _ hv)) onLine onCircle
      refine ⟨G, j, newRank, fun p hp => (List.mem_cons.mp hp).elim (fun eq => eq.symm ▸ point) ?_⟩
      exact fun prev => ⟨inclusion (all p prev).1, inclusion (all p prev).2⟩
  | circleCircle _ ho hq hu hv hw hz distinct first second ih =>
      obtain ⟨F, _, rank, all⟩ := ih
      obtain ⟨G, inclusion, ⟨j, newRank⟩, point⟩ := two_circle_intersection_extension rank distinct (all _ ho) (all _ hq)
        (squaredDistance_mem (all _ hu) (all _ hv)) (squaredDistance_mem (all _ hw) (all _ hz)) first second
      refine ⟨G, j, newRank, fun p hp => (List.mem_cons.mp hp).elim (fun eq => eq.symm ▸ point) ?_⟩
      exact fun prev => ⟨inclusion (all p prev).1, inclusion (all p prev).2⟩

theorem cannot_construct_doubled_cube_side {known : List Point} (construction : Constructed known) {p q : Point}
    (hp : p ∈ known) (hq : q ∈ known) : (Real.sqrt (squaredDistance p q)) ^ 3 ≠ 2 := by
  obtain ⟨F, _, rank, all⟩ := constructed_points_share_power_of_two_field construction
  let side := Real.sqrt (squaredDistance p q)
  have sideSquared : side ^ 2 ∈ F := by
    rw [Real.sq_sqrt (by unfold squaredDistance; positivity)]
    exact squaredDistance_mem (all p hp) (all q hq)
  obtain ⟨j, newRank⟩ := adjoining_square_root_preserves_power_of_two_degree F sideSquared rank
  exact fun cube => cube_doubling_degree_obstruction _ newRank cube (mem_adjoin_simple_self F side)

theorem cannot_construct_trisection_point {known : List Point} (construction : Constructed known) {p : Point}
    (member : p ∈ known) : p.1 ≠ Real.cos (Real.pi / 9) := by
  obtain ⟨F, _, rank, all⟩ := constructed_points_share_power_of_two_field construction
  exact fun eq => sixty_degree_trisection_degree_obstruction F rank (eq ▸ (all p member).1)

theorem cannot_square_unit_circle_of_transcendental_pi (piTranscendental : Transcendental ℚ Real.pi)
    {known : List Point} (construction : Constructed known) {p q : Point} (hp : p ∈ known) (hq : q ∈ known) :
    squaredDistance p q ≠ Real.pi := by
  obtain ⟨F, k, rank, all⟩ := constructed_points_share_power_of_two_field construction
  let : Module.Finite ℚ F := Module.finite_of_finrank_pos (by rw [rank]; positivity)
  intro square
  have piMem : Real.pi ∈ F := square ▸ squaredDistance_mem (all p hp) (all q hq)
  exact piTranscendental ((IsAlgebraic.of_finite ℚ (⟨Real.pi, piMem⟩ : F)).algHom F.val)

end MathTraverse.ConstructiblePoints
