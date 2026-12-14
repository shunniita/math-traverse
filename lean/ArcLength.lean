module

public import RealGeometry
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathTraverse.ArcLength

open CoordinateGeometry
open Filter
open scoped Topology

noncomputable def polygonalLength (a : Point ℝ) : List (Point ℝ) → ℝ
  | [] => 0
  | b :: rest => distance a b + polygonalLength b rest

theorem chord_le_polygonalLength (a b : Point ℝ) (vertices : List (Point ℝ)) :
    distance a b ≤ polygonalLength a (vertices ++ [b]) := by
  induction vertices generalizing a with
  | nil => simp [polygonalLength]
  | cons v rest ih =>
    exact (distance_triangle a v b).trans (add_le_add_right (ih v) (distance a v))

theorem polygonalLength_le_insert (a v w : Point ℝ) (before after : List (Point ℝ)) :
    polygonalLength a (before ++ w :: after) ≤
      polygonalLength a (before ++ v :: w :: after) := by
  induction before generalizing a with
  | nil =>
    simp only [List.nil_append, polygonalLength, ← add_assoc]
    exact add_le_add_left (distance_triangle a v w) _
  | cons b before ih =>
    exact add_le_add_right (ih b) (distance a b)

private theorem polygonalLength_join (a c : Point ℝ) (left right : List (Point ℝ)) :
    polygonalLength a (left ++ c :: right) =
      polygonalLength a (left ++ [c]) + polygonalLength c right := by
  induction left generalizing a with
  | nil => simp [polygonalLength]
  | cons p rest ih =>
    simp only [List.cons_append, polygonalLength, ih p, add_assoc]

private theorem polygonalLength_reverse (a b : Point ℝ) (vertices : List (Point ℝ)) :
    polygonalLength a (vertices ++ [b]) = polygonalLength b (vertices.reverse ++ [a]) := by
  induction vertices generalizing a with
  | nil => simp [polygonalLength, distance_comm]
  | cons p rest ih =>
    change distance a p + polygonalLength p (rest ++ [b]) =
      polygonalLength b ((p :: rest).reverse ++ [a])
    rw [List.reverse_cons, List.append_assoc]
    simp only [List.singleton_append]
    rw [polygonalLength_join b p rest.reverse [a], ← ih p]
    simp [polygonalLength, distance_comm a p, add_comm]

private theorem polygonalLength_isometry (f : Point ℝ → Point ℝ)
    (preserves : ∀ a b, distance (f a) (f b) = distance a b)
    (a : Point ℝ) (vertices : List (Point ℝ)) :
    polygonalLength (f a) (vertices.map f) = polygonalLength a vertices := by
  induction vertices generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, polygonalLength, preserves, ih b]

noncomputable def partitionLength (curve : ℝ → Point ℝ) (a b : ℝ) (interior : List ℝ) : ℝ :=
  polygonalLength (curve a) (interior.map curve ++ [curve b])

def inscribedLengths (curve : ℝ → Point ℝ) (a b : ℝ) : Set ℝ :=
  {d | ∃ interior : List ℝ, (a :: (interior ++ [b])).Pairwise (· < ·) ∧
    d = partitionLength curve a b interior}

theorem chord_length_mem_inscribedLengths (curve : ℝ → Point ℝ) {a b : ℝ} (hab : a < b) :
    distance (curve a) (curve b) ∈ inscribedLengths curve a b := by
  refine ⟨[], ?_, ?_⟩
  · simpa using hab
  · simp [partitionLength, polygonalLength]

theorem arc_sup_exists (curve : ℝ → Point ℝ) {a b : ℝ} (hab : a < b)
    (bounded : BddAbove (inscribedLengths curve a b)) :
    ∃ L, IsLUB (inscribedLengths curve a b) L :=
  ⟨sSup (inscribedLengths curve a b),
    isLUB_csSup ⟨_, chord_length_mem_inscribedLengths curve hab⟩ bounded⟩

theorem chord_le_arc (curve : ℝ → Point ℝ) {a b L : ℝ} (hab : a < b)
    (length : IsLUB (inscribedLengths curve a b) L) :
    distance (curve a) (curve b) ≤ L :=
  length.1 (chord_length_mem_inscribedLengths curve hab)

private theorem partition_join (curve : ℝ → Point ℝ) {a b c l r : ℝ}
    (hl : l ∈ inscribedLengths curve a c) (hr : r ∈ inscribedLengths curve c b) :
    l + r ∈ inscribedLengths curve a b := by
  obtain ⟨left, hleft, rfl⟩ := hl
  obtain ⟨right, hright, rfl⟩ := hr
  refine ⟨left ++ c :: right, ?_, ?_⟩
  · change ((a :: left) ++ [c]).Pairwise (· < ·) at hleft
    have fromLeft := List.pairwise_append.mp hleft
    have fromRight := (List.pairwise_cons.mp hright).1
    rw [List.append_assoc]
    change ((a :: left) ++ (c :: (right ++ [b]))).Pairwise (· < ·)
    apply List.pairwise_append.mpr
    refine ⟨fromLeft.1, hright, ?_⟩
    intro x hx y hy
    have hxc := fromLeft.2.2 x hx c (by simp)
    rcases List.mem_cons.mp hy with he | ht
    · exact he.symm ▸ hxc
    · exact hxc.trans (fromRight y ht)
  · unfold partitionLength
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact (polygonalLength_join (curve a) (curve c) (left.map curve)
      (right.map curve ++ [curve b])).symm

private theorem subdivide_partition (curve : ℝ → Point ℝ) {a b c : ℝ}
    (hac : a < c) (hcb : c < b) (interior : List ℝ)
    (ordered : (a :: (interior ++ [b])).Pairwise (· < ·)) :
    ∃ l ∈ inscribedLengths curve a c, ∃ r ∈ inscribedLengths curve c b,
      partitionLength curve a b interior ≤ l + r := by
  induction interior generalizing a with
  | nil =>
    refine ⟨_, chord_length_mem_inscribedLengths curve hac,
      _, chord_length_mem_inscribedLengths curve hcb, ?_⟩
    simpa [partitionLength, polygonalLength] using distance_triangle (curve a) (curve c) (curve b)
  | cons t rest ih =>
    have head := List.pairwise_cons.mp ordered
    have hat : a < t := head.1 t (by simp)
    rcases lt_trichotomy t c with htc | he | hct
    · obtain ⟨l, ⟨left, hleft, rfl⟩, r, hr, hsplit⟩ := ih htc head.2
      refine ⟨partitionLength curve a c (t :: left), ⟨t :: left, ?_, rfl⟩,
        r, hr, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, hleft⟩
        intro x hx
        rcases List.mem_cons.mp hx with he | ht
        · exact he.symm ▸ hat
        · exact hat.trans ((List.pairwise_cons.mp hleft).1 x ht)
      · simp only [partitionLength, List.map_cons, List.cons_append, polygonalLength] at hsplit ⊢
        linarith
    · subst t
      refine ⟨_, chord_length_mem_inscribedLengths curve hac,
        partitionLength curve c b rest, ⟨rest, head.2, rfl⟩, ?_⟩
      simp [partitionLength, polygonalLength]
    · have splitRight : (c :: ((t :: rest) ++ [b])).Pairwise (· < ·) := by
        refine List.pairwise_cons.mpr ⟨?_, head.2⟩
        intro x hx
        rcases List.mem_cons.mp hx with he | ht
        · exact he.symm ▸ hct
        · exact hct.trans ((List.pairwise_cons.mp head.2).1 x ht)
      refine ⟨_, chord_length_mem_inscribedLengths curve hac,
        partitionLength curve c b (t :: rest), ⟨t :: rest, splitRight, rfl⟩, ?_⟩
      have h := distance_triangle (curve a) (curve c) (curve t)
      simp only [partitionLength, List.map_cons, List.cons_append, polygonalLength]
      linarith

theorem arc_lub_add (curve : ℝ → Point ℝ) {a b c left right : ℝ}
    (hac : a < c) (hcb : c < b)
    (hl : IsLUB (inscribedLengths curve a c) left)
    (hr : IsLUB (inscribedLengths curve c b) right) :
    IsLUB (inscribedLengths curve a b) (left + right) := by
  constructor
  · intro d hd
    obtain ⟨interior, ordered, rfl⟩ := hd
    obtain ⟨l, hleft, r, hright, split⟩ := subdivide_partition curve hac hcb interior ordered
    exact split.trans (add_le_add (hl.1 hleft) (hr.1 hright))
  · intro whole upper
    have hlbound : left ≤ whole - right := by
      apply hl.2
      intro l hleft
      have hrbound : right ≤ whole - l := by
        apply hr.2
        intro r hright
        have h := upper (partition_join curve hleft hright)
        linarith
      linarith
    linarith

theorem arc_additive (curve : ℝ → Point ℝ) {a b c whole left right : ℝ}
    (hac : a < c) (hcb : c < b) (full : IsLUB (inscribedLengths curve a b) whole)
    (hl : IsLUB (inscribedLengths curve a c) left)
    (hr : IsLUB (inscribedLengths curve c b) right) : whole = left + right := by
  have joined := arc_lub_add curve hac hcb hl hr
  exact le_antisymm (full.2 joined.1) (joined.2 full.1)

private theorem distance_le_variation {curve : ℝ → Point ℝ} {a b : ℝ}
    (horizontal : (curve a).x ≤ (curve b).x) (vertical : (curve b).y ≤ (curve a).y) :
    distance (curve a) (curve b) ≤ (curve b).x - (curve a).x + ((curve a).y - (curve b).y) := by
  have h := distance_le_coordinate_steps (curve a) (curve b)
  rw [abs_of_nonneg (sub_nonneg.mpr horizontal), abs_of_nonpos (sub_nonpos.mpr vertical)] at h
  simpa only [neg_sub] using h

theorem polygonal_bounded_by_steps (curve : ℝ → Point ℝ) (potential : ℝ → ℝ) {lo hi : ℝ}
    (step : ∀ {s t}, s ∈ Set.Icc lo hi → t ∈ Set.Icc lo hi → s < t →
      distance (curve s) (curve t) ≤ potential s - potential t)
    {a b : ℝ} (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi)
    (interior : List ℝ) (ordered : (a :: (interior ++ [b])).Pairwise (· < ·)) :
    polygonalLength (curve a) (interior.map curve ++ [curve b]) ≤
      potential a - potential b := by
  induction interior generalizing a with
  | nil =>
    have hab : a < b := (List.pairwise_cons.mp ordered).1 b (by simp)
    simpa [polygonalLength] using step ha hb hab
  | cons t interior ih =>
    have h := List.pairwise_cons.mp ordered
    have hat : a < t := h.1 t (by simp)
    have htb : t < b := (List.pairwise_cons.mp h.2).1 b (by simp)
    have ht : t ∈ Set.Icc lo hi := ⟨ha.1.trans hat.le, htb.le.trans hb.2⟩
    have first := step ha ht hat
    have rest := ih ht h.2
    simp only [List.map_cons, List.cons_append, polygonalLength]
    linarith

theorem polygonal_bounded_of_monotone_coordinates (curve : ℝ → Point ℝ) {lo hi : ℝ}
    (horizontal : MonotoneOn (fun t => (curve t).x) (Set.Icc lo hi))
    (vertical : AntitoneOn (fun t => (curve t).y) (Set.Icc lo hi))
    {a b : ℝ} (ha : a ∈ Set.Icc lo hi) (hb : b ∈ Set.Icc lo hi)
    (interior : List ℝ) (ordered : (a :: (interior ++ [b])).Pairwise (· < ·)) :
    polygonalLength (curve a) (interior.map curve ++ [curve b]) ≤
      (curve b).x - (curve a).x + ((curve a).y - (curve b).y) := by
  have lengthBound := polygonal_bounded_by_steps curve (fun t => (curve t).y - (curve t).x)
    (lo := lo) (hi := hi) (by
      intro s t hs ht hst
      have h := distance_le_variation (horizontal hs ht hst.le) (vertical hs ht hst.le)
      linarith) ha hb interior ordered
  linarith

noncomputable def upperCircle (t : ℝ) : Point ℝ := ⟨t, Real.sqrt (1 - t ^ 2)⟩

theorem upperCircle_on_circle {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (upperCircle t).x ^ 2 + (upperCircle t).y ^ 2 = 1 := by
  have h₀ : -1 ≤ t := ht.1
  have h₁ : t ≤ 1 := ht.2
  have h : 0 ≤ (1 - t) * (1 + t) := mul_nonneg (by linarith) (by linarith)
  unfold upperCircle
  dsimp
  rw [Real.sq_sqrt (by nlinarith)]
  ring

noncomputable def upperArcLength (a b : ℝ) : ℝ :=
  sSup (inscribedLengths upperCircle a b)

private theorem upperCircle_height_antitone {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (upperCircle v).y ≤ (upperCircle u).y := by
  have h := mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ v + u by linarith)
  apply Real.sqrt_le_sqrt
  nlinarith

theorem rightQuarter_arc_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    IsLUB (inscribedLengths upperCircle a b) (upperArcLength a b) ∧
      upperArcLength a b ≤ b - a + ((upperCircle a).y - (upperCircle b).y) := by
  have horizontal : MonotoneOn (fun t => (upperCircle t).x) (Set.Icc (0 : ℝ) 1) := by
    intro a ha b hb hab
    exact hab
  have vertical : AntitoneOn (fun t => (upperCircle t).y) (Set.Icc (0 : ℝ) 1) :=
    fun _ ha _ _ hab => upperCircle_height_antitone ha.1 hab
  have bound : b - a + ((upperCircle a).y - (upperCircle b).y) ∈
      upperBounds (inscribedLengths upperCircle a b) := by
    intro d hd
    obtain ⟨interior, ordered, he⟩ := hd
    have h := polygonal_bounded_of_monotone_coordinates upperCircle horizontal vertical
      ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ interior ordered
    change d = polygonalLength (upperCircle a) (interior.map upperCircle ++ [upperCircle b]) at he
    rw [← he] at h
    exact h
  have lub : IsLUB (inscribedLengths upperCircle a b) (upperArcLength a b) :=
    isLUB_csSup ⟨_, chord_length_mem_inscribedLengths upperCircle hab⟩ ⟨_, bound⟩
  exact ⟨lub, lub.2 bound⟩

theorem unitQuarter_has_length :
    ∃ L, IsLUB (inscribedLengths upperCircle 0 1) L ∧ L ≤ 2 := by
  obtain ⟨lub, bound⟩ := rightQuarter_arc_bounds le_rfl le_rfl (by norm_num : (0 : ℝ) < 1)
  refine ⟨_, lub, ?_⟩
  norm_num [upperCircle] at bound
  exact bound

theorem height_arc_bounds {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    (upperCircle t).y ≤ upperArcLength t 1 ∧
      upperArcLength t 1 ≤ (upperCircle t).y + (upperCircle t).y ^ 2 := by
  obtain ⟨lub, bound⟩ := rightQuarter_arc_bounds ht₀ le_rfl ht₁
  have h₁ : (upperCircle 1).y = 0 := by simp [upperCircle]
  have ht : 0 ≤ (upperCircle t).y := Real.sqrt_nonneg _
  constructor
  · have h := vertical_displacement_le_distance (upperCircle t) (upperCircle 1)
    rw [h₁, zero_sub, abs_neg, abs_of_nonneg ht] at h
    exact h.trans (chord_le_arc upperCircle ht₁ lub)
  · have unit := upperCircle_on_circle ⟨by linarith, ht₁.le⟩
    change t ^ 2 + (upperCircle t).y ^ 2 = 1 at unit
    have hprod : 0 ≤ t * (1 - t) := mul_nonneg ht₀ (by linarith)
    rw [h₁, sub_zero] at bound
    nlinarith

private theorem rightQuarter_step_bound {a s t : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hs : s ∈ Set.Icc a 1) (ht : t ∈ Set.Icc a 1) (hst : s < t) :
    distance (upperCircle s) (upperCircle t) ≤
      (upperCircle s).y - (upperCircle t).y + ((1 - a) / (upperCircle a).y) * (t - s) := by
  let ya := (upperCircle a).y
  let ys := (upperCircle s).y
  let yt := (upperCircle t).y
  let dx := t - s
  let dy := ys - yt
  have aCircle : a ^ 2 + ya ^ 2 = 1 := upperCircle_on_circle ⟨by linarith, ha₁.le⟩
  have sCircle : s ^ 2 + ys ^ 2 = 1 := upperCircle_on_circle ⟨by linarith [hs.1], hs.2⟩
  have tCircle : t ^ 2 + yt ^ 2 = 1 := upperCircle_on_circle ⟨by linarith [ht.1], ht.2⟩
  have ya₀ : 0 < ya := by
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (sub_pos.mpr ha₁) (show 0 < 1 + a by linarith)]
  have hdx : 0 ≤ dx := sub_nonneg.mpr hst.le
  have ys_le : ys ≤ ya := upperCircle_height_antitone ha₀ hs.1
  have yt_le : yt ≤ ys := upperCircle_height_antitone (ha₀.trans hs.1) hst.le
  have hdy : 0 ≤ dy := sub_nonneg.mpr yt_le
  have left : dx * (2 * a) ≤ dx * (t + s) := mul_le_mul_of_nonneg_left (by linarith [ht.1, hs.1]) hdx
  have right : dy * (ys + yt) ≤ dy * (2 * ya) := mul_le_mul_of_nonneg_left (by linarith) hdy
  have chordSlope : a * dx ≤ ya * dy := by
    have id : dx * (t + s) = dy * (ys + yt) := by
      dsimp only [dx, dy]
      nlinarith
    rw [id] at left
    linarith
  let c := dx / ya
  have c₀ : 0 ≤ c := div_nonneg hdx ya₀.le
  have cSlope : c * a ≤ dy := by
    dsimp only [c]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ ya₀).mpr (by simpa only [mul_comm] using chordSlope)
  let vertex : Point ℝ := ⟨t, ys - c * a⟩
  have first : distance (upperCircle s) vertex = c := by
    have horizontal : dx = c * ya := (div_mul_cancel₀ dx ya₀.ne').symm
    unfold distance distanceSquared
    change Real.sqrt (dx ^ 2 + (ys - c * a - ys) ^ 2) = c
    have factors : dx ^ 2 + (ys - c * a - ys) ^ 2 = c ^ 2 * (a ^ 2 + ya ^ 2) := by
      rw [horizontal]
      ring
    rw [factors, aCircle, mul_one, Real.sqrt_sq_eq_abs, abs_of_nonneg c₀]
  have second : distance vertex (upperCircle t) = dy - c * a := by
    unfold distance distanceSquared
    change Real.sqrt ((t - t) ^ 2 + (yt - (ys - c * a)) ^ 2) = dy - c * a
    rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Real.sqrt_sq_eq_abs]
    have h : yt - (ys - c * a) ≤ 0 := by dsimp only [dy] at cSlope; linarith
    rw [abs_of_nonpos h]
    dsimp only [dy]
    ring
  calc
    _ ≤ distance (upperCircle s) vertex + distance vertex (upperCircle t) := distance_triangle _ _ _
    _ = _ := by
      rw [first, second]
      change c + (dy - c * a) = dy + (1 - a) / ya * dx
      unfold c
      ring

theorem rightQuarter_arc_le_tangent_path {a : ℝ} (ha : 0 ≤ a) (h₁ : a < 1) :
    upperArcLength a 1 ≤ 2 * ((upperCircle a).y / (1 + a)) := by
  let ya := (upperCircle a).y
  have ya₀ : 0 < ya := by
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (sub_pos.mpr h₁) (show 0 < 1 + a by linarith)]
  have unit : a ^ 2 + ya ^ 2 = 1 := upperCircle_on_circle ⟨by linarith, h₁.le⟩
  have conversion : (1 - a) / ya = ya / (1 + a) := by
    apply (div_eq_div_iff ya₀.ne' (show 1 + a ≠ 0 by linarith)).mpr
    nlinarith
  have lub := (rightQuarter_arc_bounds ha le_rfl h₁).1
  apply lub.2
  intro d hd
  obtain ⟨interior, ordered, rfl⟩ := hd
  have bound := polygonal_bounded_by_steps upperCircle
    (fun t => (upperCircle t).y - (1 - a) / ya * t) (lo := a) (hi := 1) (by
      intro s t hs ht hst
      have h := rightQuarter_step_bound ha h₁ hs ht hst
      change _ ≤ (upperCircle s).y - (upperCircle t).y + ((1 - a) / ya) * (t - s) at h
      linarith) ⟨le_rfl, h₁.le⟩ ⟨h₁.le, le_rfl⟩ interior ordered
  have zero : (upperCircle 1).y = 0 := by norm_num [upperCircle]
  rw [zero, conversion] at bound
  have product : ya / (1 + a) * (1 + a) = ya := div_mul_cancel₀ _ (by linarith)
  change _ ≤ 2 * (ya / (1 + a))
  change partitionLength upperCircle a 1 interior ≤ _ at bound
  nlinarith

theorem rightQuarter_arc_tangent_bound {a : ℝ} (ha : 0 < a) (h₁ : a < 1) :
    upperArcLength a 1 ≤ (upperCircle a).y / a := by
  apply (rightQuarter_arc_le_tangent_path ha.le h₁).trans
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (show 0 < 1 + a by linarith) ha).mpr
  have positive : 0 ≤ (upperCircle a).y := Real.sqrt_nonneg _
  nlinarith [mul_nonneg positive (sub_nonneg.mpr h₁.le)]

theorem height_div_arc_tends_one :
    Tendsto (fun t : ℝ => (upperCircle t).y / upperArcLength t 1) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have lowerContinuous : ContinuousAt (fun t : ℝ => 1 / (1 + (upperCircle t).y)) 1 := by
    apply continuousAt_const.div
    · have inner : ContinuousAt (fun t : ℝ => 1 - t ^ 2) 1 :=
        continuousAt_const.sub (continuousAt_id.pow 2)
      exact continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp inner)
    · simp [upperCircle]
  have lowerLimit : Tendsto (fun t : ℝ => 1 / (1 + (upperCircle t).y)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa [upperCircle] using lowerContinuous.tendsto.mono_left nhdsWithin_le_nhds
  have aboveZero : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Set.Ioi (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have belowOne : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Set.Iio (1 : ℝ) := self_mem_nhdsWithin
  have bounds : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
      1 / (1 + (upperCircle t).y) ≤ (upperCircle t).y / upperArcLength t 1 ∧
        (upperCircle t).y / upperArcLength t 1 ≤ 1 := (aboveZero.and belowOne).mono fun t ht => by
    have ht₀ : 0 < t := ht.1
    have ht₁ : t < 1 := ht.2
    obtain ⟨lower, upper⟩ := height_arc_bounds ht₀.le ht₁
    have hp : 0 < (1 - t) * (1 + t) := mul_pos (by linarith) (by linarith)
    have hpos : 0 < (upperCircle t).y := Real.sqrt_pos.mpr (by nlinarith)
    have hlength : 0 < upperArcLength t 1 := hpos.trans_le lower
    have hdenom : 0 < 1 + (upperCircle t).y := by linarith
    have boundLower : 1 / (1 + (upperCircle t).y) ≤ (upperCircle t).y / upperArcLength t 1 :=
      (div_le_div_iff₀ hdenom hlength).mpr (by nlinarith)
    have boundUpper : (upperCircle t).y / upperArcLength t 1 ≤ 1 :=
      (div_le_one₀ hlength).mpr lower
    exact ⟨boundLower, boundUpper⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lowerLimit tendsto_const_nhds
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

def reflectY (p : Point ℝ) : Point ℝ := ⟨p.x, -p.y⟩

private theorem distance_reflectY (a b : Point ℝ) : distance (reflectY a) (reflectY b) = distance a b := by
  unfold distance
  congr 1
  simp only [distanceSquared, reflectY]
  ring

private theorem left_quarter_has_length :
    ∃ L, IsLUB (inscribedLengths upperCircle (-1) 0) L ∧ L ≤ 2 := by
  let reflected (t : ℝ) := reflectY (upperCircle t)
  have horizontal : MonotoneOn (fun t => (reflected t).x) (Set.Icc (-1 : ℝ) 0) := by
    intro a ha b hb hab
    exact hab
  have vertical : AntitoneOn (fun t => (reflected t).y) (Set.Icc (-1 : ℝ) 0) := by
    intro a ha b hb hab
    have ha₀ : a ≤ 0 := ha.2
    have hb₀ : b ≤ 0 := hb.2
    have hprod : 0 ≤ (b - a) * (-b - a) := mul_nonneg (by linarith) (by linarith)
    change -Real.sqrt (1 - b ^ 2) ≤ -Real.sqrt (1 - a ^ 2)
    exact neg_le_neg (Real.sqrt_le_sqrt (by nlinarith))
  have bound : (2 : ℝ) ∈ upperBounds (inscribedLengths upperCircle (-1) 0) := by
    intro d hd
    obtain ⟨interior, ordered, he⟩ := hd
    have h := polygonal_bounded_of_monotone_coordinates reflected horizontal vertical
      (show (-1 : ℝ) ∈ Set.Icc (-1) 0 by norm_num)
      (show (0 : ℝ) ∈ Set.Icc (-1) 0 by norm_num) interior ordered
    have same := polygonalLength_isometry reflectY distance_reflectY (upperCircle (-1))
      (interior.map upperCircle ++ [upperCircle 0])
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def] at same
    change polygonalLength (reflected (-1)) (interior.map reflected ++ [reflected 0]) =
      partitionLength upperCircle (-1) 0 interior at same
    rw [same, ← he] at h
    norm_num [reflected, reflectY, upperCircle] at h
    exact h
  obtain ⟨L, lub⟩ := arc_sup_exists upperCircle (by norm_num : (-1 : ℝ) < 0) ⟨2, bound⟩
  exact ⟨L, lub, lub.2 bound⟩

theorem upperSemicircle_has_length :
    ∃ L, IsLUB (inscribedLengths upperCircle (-1) 1) L ∧ 2 ≤ L ∧ L ≤ 4 := by
  obtain ⟨l, left, hleft⟩ := left_quarter_has_length
  obtain ⟨r, right, hright⟩ := unitQuarter_has_length
  have full := arc_lub_add upperCircle (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)
    left right
  refine ⟨l + r, full, ?_, by linarith⟩
  have chord := chord_le_arc upperCircle (by norm_num : (-1 : ℝ) < 1) full
  have square : distanceSquared (upperCircle (-1)) (upperCircle 1) = (2 : ℝ) ^ 2 := by
    norm_num [distanceSquared, upperCircle]
  unfold distance at chord
  rw [square, Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num)] at chord
  exact chord

private def reflectX (p : Point ℝ) : Point ℝ := ⟨-p.x, p.y⟩

private theorem distance_reflectX (a b : Point ℝ) : distance (reflectX a) (reflectX b) = distance a b := by
  unfold distance
  congr 1
  simp only [distanceSquared, reflectX]
  ring

private theorem upperCircle_neg (t : ℝ) : upperCircle (-t) = reflectX (upperCircle t) := by
  simp [upperCircle, reflectX]

private theorem reflected_partition_length (a b : ℝ) (interior : List ℝ) :
    partitionLength upperCircle (-b) (-a) (interior.reverse.map (fun x => -x)) =
      partitionLength upperCircle a b interior := by
  unfold partitionLength
  have vertices : (interior.reverse.map (fun x => -x)).map upperCircle =
      (interior.reverse.map upperCircle).map reflectX := by
    simp only [List.map_map, Function.comp_def, upperCircle_neg]
  rw [vertices, upperCircle_neg, upperCircle_neg]
  have reflected := polygonalLength_isometry reflectX distance_reflectX (upperCircle b)
    (interior.reverse.map upperCircle ++ [upperCircle a])
  simp only [List.map_append, List.map_cons, List.map_nil] at reflected
  rw [reflected]
  simpa only [List.map_reverse] using
    (polygonalLength_reverse (upperCircle a) (upperCircle b) (interior.map upperCircle)).symm

private theorem reflect_inscribed_length {a b L : ℝ}
    (h : L ∈ inscribedLengths upperCircle a b) :
    L ∈ inscribedLengths upperCircle (-b) (-a) := by
  obtain ⟨interior, ordered, he⟩ := h
  refine ⟨interior.reverse.map (fun x => -x), ?_, he.trans (reflected_partition_length a b interior).symm⟩
  have rev : (a :: (interior ++ [b])).reverse.Pairwise (fun x y => -x < -y) :=
    List.pairwise_reverse.mpr (ordered.imp fun hlt => neg_lt_neg hlt)
  have mapped : ((a :: (interior ++ [b])).reverse.map (fun x => -x)).Pairwise (· < ·) :=
    List.pairwise_map.mpr rev
  simpa only [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.reverse_nil, List.map_cons, List.map_append, List.map_nil, List.nil_append,
    List.cons_append] using mapped

theorem inscribedLengths_reflection (a b : ℝ) :
    inscribedLengths upperCircle a b = inscribedLengths upperCircle (-b) (-a) := by
  ext x
  constructor
  · exact reflect_inscribed_length
  · intro h
    simpa only [neg_neg] using reflect_inscribed_length h

theorem inscribedLengths_leftQuarter_eq_rightQuarter :
    inscribedLengths upperCircle (-1) 0 = inscribedLengths upperCircle 0 1 := by
  simpa only [neg_zero, neg_neg] using inscribedLengths_reflection (-1) 0

theorem upperArc_isLUB {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    IsLUB (inscribedLengths upperCircle a b) (upperArcLength a b) := by
  have left {u v : ℝ} (hu : -1 ≤ u) (hv : v ≤ 0) (huv : u < v) :
      IsLUB (inscribedLengths upperCircle u v) (upperArcLength u v) := by
    have h := (rightQuarter_arc_bounds (neg_nonneg.mpr hv) (by linarith) (neg_lt_neg huv)).1
    simpa only [upperArcLength, ← inscribedLengths_reflection u v] using h
  by_cases ha₀ : 0 ≤ a
  · exact (rightQuarter_arc_bounds ha₀ hb hab).1
  · by_cases hb₀ : b ≤ 0
    · exact left ha hb₀ hab
    · have leftLub := left ha (show (0 : ℝ) ≤ 0 from le_rfl) (lt_of_not_ge ha₀)
      have rightLub := (rightQuarter_arc_bounds le_rfl hb (lt_of_not_ge hb₀)).1
      have joined := arc_lub_add upperCircle (lt_of_not_ge ha₀) (lt_of_not_ge hb₀) leftLub rightLub
      change IsLUB _ (sSup (inscribedLengths upperCircle a b))
      rw [joined.sSup_eq]
      exact joined

noncomputable def geometricPi : ℝ := upperArcLength (-1) 1

theorem geometricPi_eq_twice_quarter : geometricPi = 2 * upperArcLength 0 1 := by
  have right := (rightQuarter_arc_bounds le_rfl le_rfl (by norm_num : (0 : ℝ) < 1)).1
  have left : IsLUB (inscribedLengths upperCircle (-1) 0) (upperArcLength 0 1) := by
    rw [inscribedLengths_leftQuarter_eq_rightQuarter]
    exact right
  have full := arc_lub_add upperCircle (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1) left right
  change sSup (inscribedLengths upperCircle (-1) 1) = 2 * upperArcLength 0 1
  rw [full.sSup_eq,
    two_mul]

def dilate (r : ℝ) (p : Point ℝ) : Point ℝ := ⟨r * p.x, r * p.y⟩

theorem distance_dilate {r : ℝ} (nonnegative : 0 ≤ r) (p q : Point ℝ) :
    distance (dilate r p) (dilate r q) = r * distance p q := by
  have squared : distanceSquared (dilate r p) (dilate r q) = r ^ 2 * distanceSquared p q := by
    simp only [distanceSquared, dilate]
    ring
  rw [distance, distance, squared, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, abs_of_nonneg nonnegative]

private theorem polygonalLength_dilate {r : ℝ} (nonnegative : 0 ≤ r) (p : Point ℝ) (vertices : List (Point ℝ)) :
    polygonalLength (dilate r p) (vertices.map (dilate r)) = r * polygonalLength p vertices := by
  induction vertices generalizing p with
  | nil => simp [polygonalLength]
  | cons q rest ih =>
    simp only [List.map_cons, polygonalLength, distance_dilate nonnegative, ih q, mul_add]

private theorem partitionLength_dilate {r : ℝ} (nonnegative : 0 ≤ r) (curve : ℝ → Point ℝ)
    (a b : ℝ) (interior : List ℝ) :
    partitionLength (dilate r ∘ curve) a b interior = r * partitionLength curve a b interior := by
  simpa only [partitionLength, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_apply] using
    polygonalLength_dilate nonnegative (curve a) (interior.map curve ++ [curve b])

theorem dilated_arc_isLUB {r a b length : ℝ} (positive : 0 < r) {curve : ℝ → Point ℝ}
    (original : IsLUB (inscribedLengths curve a b) length) :
    IsLUB (inscribedLengths (dilate r ∘ curve) a b) (r * length) := by
  constructor
  · intro d hd
    obtain ⟨interior, ordered, rfl⟩ := hd
    rw [partitionLength_dilate positive.le]
    exact mul_le_mul_of_nonneg_left (original.1 ⟨interior, ordered, rfl⟩) positive.le
  · intro M bound
    have lower : length ≤ M / r := original.2 (by
      intro d hd
      obtain ⟨interior, ordered, rfl⟩ := hd
      apply (le_div_iff₀ positive).mpr
      have scaled := bound (show partitionLength (dilate r ∘ curve) a b interior ∈
        inscribedLengths (dilate r ∘ curve) a b from ⟨interior, ordered, rfl⟩)
      rw [partitionLength_dilate positive.le] at scaled
      simpa only [mul_comm] using scaled)
    simpa only [mul_comm] using (le_div_iff₀ positive).mp lower

noncomputable def circleCircumference (r : ℝ) : ℝ :=
  sSup (inscribedLengths (dilate r ∘ upperCircle) (-1) 1) +
    sSup (inscribedLengths (reflectY ∘ (dilate r ∘ upperCircle)) (-1) 1)

theorem circle_circumference_eq_two_pi_mul_radius {r : ℝ} (positive : 0 < r) :
    circleCircumference r = 2 * geometricPi * r := by
  let upper := dilate r ∘ upperCircle
  have reflection : inscribedLengths (reflectY ∘ upper) (-1) 1 = inscribedLengths upper (-1) 1 := by
    have same (interior : List ℝ) : partitionLength (reflectY ∘ upper) (-1) 1 interior =
        partitionLength upper (-1) 1 interior := by
      simpa only [partitionLength, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_apply] using
        polygonalLength_isometry reflectY distance_reflectY (upper (-1)) (interior.map upper ++ [upper 1])
    ext d
    constructor
    · rintro ⟨interior, ordered, eq⟩
      exact ⟨interior, ordered, eq.trans (same interior)⟩
    · rintro ⟨interior, ordered, eq⟩
      exact ⟨interior, ordered, eq.trans (same interior).symm⟩
  have scaled : IsLUB (inscribedLengths upper (-1) 1) (r * geometricPi) :=
    dilated_arc_isLUB positive (upperArc_isLUB le_rfl le_rfl (by norm_num : (-1 : ℝ) < 1))
  change sSup (inscribedLengths upper (-1) 1) + sSup (inscribedLengths (reflectY ∘ upper) (-1) 1) = _
  rw [reflection, scaled.sSup_eq]
  ring

end MathTraverse.ArcLength
