module

public import ConstructiblePoints
public import SquareRootCoordinates

@[expose] public section
namespace MathTraverse.ConstructibleArithmetic

open ConstructiblePoints SquareRootCoordinates

def ConstructiblePoint (p : Point) : Prop := ∃ known : List Point, Constructed known ∧ p ∈ known

private theorem append_rational_points {known : List Point} (construction : Constructed known)
    (initial : List (ℚ × ℚ)) : Constructed (known ++ initial.map fun p => ((p.1 : ℝ), (p.2 : ℝ))) := by
  induction construction with
  | rational points => simpa only [List.map_append] using Constructed.rational (points ++ initial)
  | lineLine _ ha hb hc hd transverse first second ih =>
      exact Constructed.lineLine ih (List.mem_append_left _ ha) (List.mem_append_left _ hb)
        (List.mem_append_left _ hc) (List.mem_append_left _ hd) transverse first second
  | lineCircle _ ha hb ho hu hv distinct onLine onCircle ih =>
      exact Constructed.lineCircle ih (List.mem_append_left _ ha) (List.mem_append_left _ hb) (List.mem_append_left _ ho)
        (List.mem_append_left _ hu) (List.mem_append_left _ hv) distinct onLine onCircle
  | circleCircle _ ho hq hu hv hw hz distinct first second ih =>
      exact Constructed.circleCircle ih (List.mem_append_left _ ho) (List.mem_append_left _ hq)
        (List.mem_append_left _ hu) (List.mem_append_left _ hv) (List.mem_append_left _ hw) (List.mem_append_left _ hz)
        distinct first second

private theorem combine_constructions {left right : List Point} (first : Constructed left) (second : Constructed right) :
    ∃ known : List Point, Constructed known ∧ left ⊆ known ∧ right ⊆ known := by
  induction first with
  | rational points =>
      exact ⟨_, append_rational_points second points, fun _ => List.mem_append_right right,
        fun _ => List.mem_append_left _⟩
  | lineLine _ ha hb hc hd transverse onFirst onSecond ih =>
      obtain ⟨_, known, includesLeft, includesRight⟩ := ih
      exact ⟨_, Constructed.lineLine known (includesLeft ha) (includesLeft hb) (includesLeft hc) (includesLeft hd)
        transverse onFirst onSecond, List.cons_subset_cons _ includesLeft, List.subset_cons_of_subset _ includesRight⟩
  | lineCircle _ ha hb ho hu hv distinct onLine onCircle ih =>
      obtain ⟨_, known, includesLeft, includesRight⟩ := ih
      exact ⟨_, Constructed.lineCircle known (includesLeft ha) (includesLeft hb) (includesLeft ho) (includesLeft hu)
        (includesLeft hv) distinct onLine onCircle, List.cons_subset_cons _ includesLeft,
        List.subset_cons_of_subset _ includesRight⟩
  | circleCircle _ ho hq hu hv hw hz distinct onFirst onSecond ih =>
      obtain ⟨_, known, includesLeft, includesRight⟩ := ih
      exact ⟨_, Constructed.circleCircle known (includesLeft ho) (includesLeft hq) (includesLeft hu) (includesLeft hv)
        (includesLeft hw) (includesLeft hz) distinct onFirst onSecond, List.cons_subset_cons _ includesLeft,
        List.subset_cons_of_subset _ includesRight⟩

theorem collect_constructible_points (points : List Point) (constructed : ∀ p ∈ points, ConstructiblePoint p) :
    ∃ known : List Point, Constructed known ∧ points ⊆ known := by
  induction points with
  | nil => exact ⟨[], Constructed.rational [], List.nil_subset _⟩
  | cons p points ih =>
      obtain ⟨_, first, member⟩ := constructed p (by simp)
      obtain ⟨_, second, includes⟩ := ih (fun q hq => constructed q (List.mem_cons_of_mem _ hq))
      obtain ⟨known, history, includesFirst, includesSecond⟩ := combine_constructions first second
      exact ⟨known, history, fun q hq => (List.mem_cons.mp hq).elim (fun eq => eq.symm ▸ includesFirst member)
        (fun already => includesSecond (includes already))⟩

private theorem rational_point (x y : ℚ) : ConstructiblePoint ((x : ℝ), (y : ℝ)) :=
  ⟨_, Constructed.rational [(x, y)], by simp⟩

private theorem intersect_lines {a b c d p : Point} (ha : ConstructiblePoint a) (hb : ConstructiblePoint b)
    (hc : ConstructiblePoint c) (hd : ConstructiblePoint d) (transverse : (Line.through a b).det (Line.through c d) ≠ 0)
    (first : (Line.through a b).on p) (second : (Line.through c d).on p) : ConstructiblePoint p := by
  obtain ⟨known, history, includes⟩ := collect_constructible_points [a, b, c, d] (by simp [ha, hb, hc, hd])
  exact ⟨p :: known, Constructed.lineLine history (includes (by simp)) (includes (by simp)) (includes (by simp))
    (includes (by simp)) transverse first second, by simp⟩

private theorem intersect_line_circle {a b o u v p : Point} (ha : ConstructiblePoint a) (hb : ConstructiblePoint b)
    (ho : ConstructiblePoint o) (hu : ConstructiblePoint u) (hv : ConstructiblePoint v) (distinct : a ≠ b)
    (onLine : (Line.through a b).on p) (onCircle : squaredDistance p o = squaredDistance u v) : ConstructiblePoint p := by
  obtain ⟨known, history, includes⟩ := collect_constructible_points [a, b, o, u, v] (by simp [ha, hb, ho, hu, hv])
  exact ⟨p :: known, Constructed.lineCircle history (includes (by simp)) (includes (by simp)) (includes (by simp))
    (includes (by simp)) (includes (by simp)) distinct onLine onCircle, by simp⟩

private theorem intersect_circles {o q u v w z p : Point} (ho : ConstructiblePoint o) (hq : ConstructiblePoint q)
    (hu : ConstructiblePoint u) (hv : ConstructiblePoint v) (hw : ConstructiblePoint w) (hz : ConstructiblePoint z)
    (distinct : o ≠ q) (first : squaredDistance p o = squaredDistance u v)
    (second : squaredDistance p q = squaredDistance w z) : ConstructiblePoint p := by
  obtain ⟨known, history, includes⟩ := collect_constructible_points [o, q, u, v, w, z] (by simp [ho, hq, hu, hv, hw, hz])
  exact ⟨p :: known, Constructed.circleCircle history (includes (by simp)) (includes (by simp)) (includes (by simp))
    (includes (by simp)) (includes (by simp)) (includes (by simp)) distinct first second, by simp⟩

private theorem origin : ConstructiblePoint (0, 0) := by simpa using rational_point 0 0
private theorem unitX : ConstructiblePoint (1, 0) := by simpa using rational_point 1 0
private theorem unitY : ConstructiblePoint (0, 1) := by simpa using rational_point 0 1
private theorem unitDiagonal : ConstructiblePoint (1, 1) := by simpa using rational_point 1 1

private theorem transfer_to_axis {x : ℝ} {u v : Point} (hu : ConstructiblePoint u) (hv : ConstructiblePoint v)
    (radius : squaredDistance u v = x ^ 2) : ConstructiblePoint (x, 0) := by
  apply intersect_line_circle origin unitX origin hu hv (by norm_num) (by simp [Line.on, Line.through])
  simpa [squaredDistance] using radius.symm

private theorem add_on_axis {x y : ℝ} (hx : ConstructiblePoint (x, 0)) (hy : ConstructiblePoint (y, 0)) :
    ConstructiblePoint (x + y, 0) := by
  apply intersect_line_circle origin unitX hx hy origin (by norm_num) (by simp [Line.on, Line.through])
  simp [squaredDistance]

private theorem neg_on_axis {x : ℝ} (hx : ConstructiblePoint (x, 0)) : ConstructiblePoint (-x, 0) :=
  transfer_to_axis hx origin (by simp [squaredDistance])

private theorem turn_to_y {x : ℝ} (hx : ConstructiblePoint (x, 0)) : ConstructiblePoint (0, x) := by
  apply intersect_line_circle origin unitY origin hx origin (by norm_num) (by simp [Line.on, Line.through])
  simp [squaredDistance]

private theorem vertical_lift {x : ℝ} (hx : ConstructiblePoint (x, 0)) : ConstructiblePoint (x, 1) := by
  have plus := add_on_axis hx unitX
  have minus := add_on_axis hx (neg_on_axis unitX)
  refine intersect_circles plus minus origin unitDiagonal origin unitDiagonal ?_ ?_ ?_
  · intro equality
    have impossible : x + 1 = x + -1 := congrArg Prod.fst equality
    linarith
  · norm_num [squaredDistance]
  · norm_num [squaredDistance]

private theorem horizontal_lift {y : ℝ} (hy : ConstructiblePoint (y, 0)) : ConstructiblePoint (1, y) := by
  have plus := turn_to_y (add_on_axis hy unitX)
  have minus := turn_to_y (add_on_axis hy (neg_on_axis unitX))
  refine intersect_circles plus minus origin unitDiagonal origin unitDiagonal ?_ ?_ ?_
  · intro equality
    have impossible : y + 1 = y + -1 := congrArg Prod.snd equality
    linarith
  · norm_num [squaredDistance]
  · norm_num [squaredDistance]

private theorem combine_coordinates {x y : ℝ} (hx : ConstructiblePoint (x, 0)) (hy : ConstructiblePoint (y, 0)) :
    ConstructiblePoint (x, y) := by
  refine intersect_lines hx (vertical_lift hx) (turn_to_y hy) (horizontal_lift hy) ?_ ?_ ?_
  · norm_num [Line.det, Line.through]
  · simp [Line.on, Line.through]
  · simp [Line.on, Line.through]

private theorem mul_on_axis {x y : ℝ} (hx : ConstructiblePoint (x, 0)) (hy : ConstructiblePoint (y, 0)) :
    ConstructiblePoint (x * y, 0) := by
  have slopePoint : ConstructiblePoint (x, x * y) := by
    refine intersect_lines origin (horizontal_lift hy) hx (vertical_lift hx) ?_ ?_ ?_
    · norm_num [Line.det, Line.through]
    · simp [Line.on, Line.through, mul_comm]
    · simp [Line.on, Line.through]
  exact transfer_to_axis slopePoint hx (by simp [squaredDistance])

private theorem inv_on_axis {x : ℝ} (hx : ConstructiblePoint (x, 0)) : ConstructiblePoint (x⁻¹, 0) := by
  by_cases xZero : x = 0
  · simpa [xZero] using origin
  have slopePoint : ConstructiblePoint (1, x⁻¹) := by
    refine intersect_lines origin (vertical_lift hx) unitX unitDiagonal ?_ ?_ ?_
    · simpa [Line.det, Line.through] using xZero
    · simp [Line.on, Line.through, xZero]
    · simp [Line.on, Line.through]
  exact transfer_to_axis slopePoint unitX (by simp [squaredDistance])

private theorem sqrt_on_axis {x : ℝ} (hx : ConstructiblePoint (x, 0)) (nonnegative : 0 ≤ x) :
    ConstructiblePoint (Real.sqrt x, 0) := by
  have half : ConstructiblePoint (1 / 2, 0) := by simpa using rational_point (1 / 2) 0
  have midpoint := mul_on_axis (add_on_axis hx (neg_on_axis unitX)) half
  rw [show (x + -1) * (1 / 2) = (x - 1) / 2 by ring] at midpoint
  have root : ConstructiblePoint (0, Real.sqrt x) := by
    refine intersect_line_circle origin unitY midpoint midpoint (neg_on_axis unitX) (by norm_num) ?_ ?_
    · simp [Line.on, Line.through]
    · simp [squaredDistance, Real.sq_sqrt nonnegative]
      ring
  exact transfer_to_axis root origin (by simp [squaredDistance])

private theorem square_root_coordinate_on_axis {x : ℝ} (coordinate : SquareRootCoordinate x) : ConstructiblePoint (x, 0) := by
  induction coordinate with
  | rational q => simpa using rational_point q 0
  | add _ _ hx hy => exact add_on_axis hx hy
  | mul _ _ hx hy => exact mul_on_axis hx hy
  | neg _ hx => exact neg_on_axis hx
  | inv _ hx => exact inv_on_axis hx
  | sqrt nonnegative _ hx => exact sqrt_on_axis hx nonnegative

theorem construct_point_from_square_root_coordinates {x y : ℝ} (hx : SquareRootCoordinate x) (hy : SquareRootCoordinate y) :
    ConstructiblePoint (x, y) := combine_coordinates (square_root_coordinate_on_axis hx) (square_root_coordinate_on_axis hy)

theorem unit_direction_of_constructed_ray {x y r : ℝ} (normal : x ^ 2 + y ^ 2 = 1) (radius : r ≠ 0)
    (constructed : ConstructiblePoint (r * x, r * y)) : ConstructiblePoint (x, y) := by
  refine intersect_line_circle origin constructed origin unitX origin ?_ ?_ ?_
  · intro equal
    have xZero : x = 0 := (mul_eq_zero.mp (congrArg Prod.fst equal.symm)).resolve_left radius
    have yZero : y = 0 := (mul_eq_zero.mp (congrArg Prod.snd equal.symm)).resolve_left radius
    simp [xZero, yZero] at normal
  · simp [Line.on, Line.through]
    ring
  · simpa [squaredDistance] using normal

end MathTraverse.ConstructibleArithmetic
