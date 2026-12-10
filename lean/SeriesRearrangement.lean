module

public import Series

@[expose] public section
namespace MathTraverse.Series

open Filter Finset MathTraverse.Limits
open scoped Topology

noncomputable def positivePart (a : ℕ → ℝ) (n : ℕ) : ℝ := max (a n) 0

noncomputable def negativePart (a : ℕ → ℝ) (n : ℕ) : ℝ := max (-a n) 0

private theorem term_eq_parts (a : ℕ → ℝ) (n : ℕ) : a n = positivePart a n - negativePart a n := by
  unfold positivePart negativePart
  rcases le_total 0 (a n) with pos | neg
  · rw [max_eq_left pos, max_eq_right (neg_nonpos.mpr pos), sub_zero]
  · rw [max_eq_right neg, max_eq_left (neg_nonneg.mpr neg)]
    ring

private theorem abs_eq_parts (a : ℕ → ℝ) (n : ℕ) : |a n| = positivePart a n + negativePart a n := by
  unfold positivePart negativePart
  rcases le_total 0 (a n) with pos | neg
  · rw [abs_of_nonneg pos, max_eq_left pos, max_eq_right (neg_nonpos.mpr pos), add_zero]
  · rw [abs_of_nonpos neg, max_eq_right neg, max_eq_left (neg_nonneg.mpr neg), zero_add]

private theorem partialSums_parts (a : ℕ → ℝ) (n : ℕ) :
    partialSums a n = partialSums (positivePart a) n - partialSums (negativePart a) n := by
  simp only [partialSums, ← sum_sub_distrib, ← term_eq_parts]

private theorem abs_partialSums_parts (a : ℕ → ℝ) (n : ℕ) :
    partialSums (fun i => |a i|) n = partialSums (positivePart a) n + partialSums (negativePart a) n := by
  simp only [partialSums, ← sum_add_distrib, ← abs_eq_parts]

private theorem nonnegative_partialSums_monotone {a : ℕ → ℝ} (nonnegative : ∀ n, 0 ≤ a n) :
    Monotone (partialSums a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [partialSums, partialSums, sum_range_succ]
  exact le_add_of_nonneg_right (nonnegative n)

theorem conditional_parts_unbounded {a : ℕ → ℝ} {s : ℝ} (converges : SeriesConverges a s)
    (conditional : ¬ ∃ t, SeriesConverges (fun i => |a i|) t) :
    (∀ M, ∃ n, M < partialSums (positivePart a) n) ∧ (∀ M, ∃ n, M < partialSums (negativePart a) n) := by
  constructor
  · intro M
    by_contra! bounded
    have positive := monotone_sequence_converges_to_sup
      (nonnegative_partialSums_monotone (a := positivePart a) (fun i => le_max_right _ _))
      ⟨M, by rintro _ ⟨i, rfl⟩; exact bounded i⟩
    have identity : (fun n => partialSums (positivePart a) n - partialSums a n) = partialSums (negativePart a) :=
      funext fun n => by rw [partialSums_parts a n]; ring
    have negative := sequenceConverges_iff_tendsto.mpr
      ((sequenceConverges_iff_tendsto.mp positive).sub (sequenceConverges_iff_tendsto.mp converges))
    rw [identity] at negative
    have total := (sequence_limit_arithmetic positive negative).1
    have equal : (fun n => partialSums (positivePart a) n + partialSums (negativePart a) n) =
        partialSums (fun i => |a i|) := funext fun n => (abs_partialSums_parts a n).symm
    rw [equal] at total
    exact conditional ⟨_, total⟩
  · intro M
    by_contra! bounded
    have negative := monotone_sequence_converges_to_sup
      (nonnegative_partialSums_monotone (a := negativePart a) (fun i => le_max_right _ _))
      ⟨M, by rintro _ ⟨i, rfl⟩; exact bounded i⟩
    have identity : (fun n => partialSums a n + partialSums (negativePart a) n) = partialSums (positivePart a) :=
      funext fun n => by rw [partialSums_parts a n]; ring
    have positive := (sequence_limit_arithmetic converges negative).1
    rw [identity] at positive
    have total := (sequence_limit_arithmetic positive negative).1
    have equal : (fun n => partialSums (positivePart a) n + partialSums (negativePart a) n) =
        partialSums (fun i => |a i|) := funext fun n => (abs_partialSums_parts a n).symm
    rw [equal] at total
    exact conditional ⟨_, total⟩

private theorem unbounded_pos_after_finite {b : ℕ → ℝ} (nonnegative : ∀ n, 0 ≤ b n)
    (unbounded : ∀ M, ∃ n, M < partialSums b n) (used : Finset ℕ) (M : ℝ) :
    ∃ n : ℕ, M < ∑ i ∈ range n \ used, b i := by
  obtain ⟨n, large⟩ := unbounded (M + ∑ i ∈ used, b i)
  refine ⟨n, ?_⟩
  have before : ∑ i ∈ (range n ∩ used), b i ≤ ∑ i ∈ used, b i :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => nonnegative i)
  have parts := sum_sdiff (f := b) (s₁ := range n ∩ used) (s₂ := range n) inter_subset_left
  rw [sdiff_inter_self_left] at parts
  linarith [show partialSums b n = ∑ i ∈ range n, b i from rfl]

private theorem exists_unused_positive {a : ℕ → ℝ}
    (large : ∀ M, ∃ n, M < partialSums (positivePart a) n) (used : Finset ℕ) :
    ∃ i, i ∉ used ∧ 0 ≤ a i := by
  by_contra! none
  obtain ⟨n, pos⟩ := unbounded_pos_after_finite (b := positivePart a) (fun _ => le_max_right _ _) large used 0
  have zero : ∑ i ∈ range n \ used, positivePart a i = 0 := by
    apply sum_eq_zero
    intro i hi
    exact max_eq_right (none i (mem_sdiff.mp hi).2).le
  rw [zero] at pos
  exact (lt_irrefl 0) pos

private theorem exists_unused_negative {a : ℕ → ℝ}
    (large : ∀ M, ∃ n, M < partialSums (negativePart a) n) (used : Finset ℕ) :
    ∃ i, i ∉ used ∧ a i < 0 := by
  by_contra! none
  obtain ⟨n, pos⟩ := unbounded_pos_after_finite (b := negativePart a) (fun _ => le_max_right _ _) large used 0
  have zero : ∑ i ∈ range n \ used, negativePart a i = 0 := by
    apply sum_eq_zero
    intro i hi
    exact max_eq_right (neg_nonpos.mpr (none i (mem_sdiff.mp hi).2))
  rw [zero] at pos
  exact (lt_irrefl 0) pos

private structure GreedyOrder where
  term : ℕ → ℝ
  positiveUnbounded : ∀ M, ∃ n, M < partialSums (positivePart term) n
  negativeUnbounded : ∀ M, ∃ n, M < partialSums (negativePart term) n
  target : Finset ℕ → ℝ
  target_monotone : Monotone target
  target_insert_nonnegative : ∀ used i, 0 ≤ term i → target (insert i used) = target used

namespace GreedyOrder

private noncomputable def total (order : GreedyOrder) (used : Finset ℕ) : ℝ := ∑ i ∈ used, order.term i

private noncomputable def next (order : GreedyOrder) (used : Finset ℕ) : ℕ := by
  classical
  exact if order.total used ≤ order.target used then
    Nat.find (exists_unused_positive order.positiveUnbounded used)
  else Nat.find (exists_unused_negative order.negativeUnbounded used)

private theorem next_unused (order : GreedyOrder) (used : Finset ℕ) : order.next used ∉ used := by
  classical
  unfold next
  split
  · exact (Nat.find_spec (exists_unused_positive order.positiveUnbounded used)).1
  · exact (Nat.find_spec (exists_unused_negative order.negativeUnbounded used)).1

private theorem next_nonnegative (order : GreedyOrder) {used : Finset ℕ}
    (below : order.total used ≤ order.target used) :
    0 ≤ order.term (order.next used) := by
  classical
  unfold next
  rw [ite_eq_left below]
  exact (Nat.find_spec (exists_unused_positive order.positiveUnbounded used)).2

private theorem next_negative (order : GreedyOrder) {used : Finset ℕ}
    (above : order.target used < order.total used) :
    order.term (order.next used) < 0 := by
  classical
  unfold next
  rw [ite_eq_right above.not_ge]
  exact (Nat.find_spec (exists_unused_negative order.negativeUnbounded used)).2

private theorem next_le_of_branch (order : GreedyOrder) {used : Finset ℕ} {j : ℕ} (available : j ∉ used)
    (side : (0 ≤ order.term j) ↔ order.total used ≤ order.target used) : order.next used ≤ j := by
  classical
  unfold next
  split
  · rename_i lower
    exact Nat.find_min' (exists_unused_positive order.positiveUnbounded used) ⟨available, side.mpr lower⟩
  · rename_i upper
    exact Nat.find_min' (exists_unused_negative order.negativeUnbounded used)
      ⟨available, lt_of_not_ge (fun hj => upper (side.mp hj))⟩

private noncomputable def used (order : GreedyOrder) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => insert (order.next (order.used n)) (order.used n)

private noncomputable def index (order : GreedyOrder) (n : ℕ) : ℕ := order.next (order.used n)

private theorem used_succ (order : GreedyOrder) (n : ℕ) :
    order.used (n + 1) = insert (order.index n) (order.used n) := rfl

private noncomputable def sum (order : GreedyOrder) (n : ℕ) : ℝ := order.total (order.used n)

private theorem used_monotone (order : GreedyOrder) : Monotone order.used :=
  monotone_nat_of_le_succ fun n => subset_insert _ (order.used n)

private theorem index_unused (order : GreedyOrder) (n : ℕ) : order.index n ∉ order.used n :=
  order.next_unused _

private theorem index_mem_used (order : GreedyOrder) {i n : ℕ} (earlier : i < n) : order.index i ∈ order.used n :=
  order.used_monotone (Nat.succ_le_of_lt earlier) (mem_insert_self _ _)

private theorem index_injective (order : GreedyOrder) : Function.Injective order.index := by
  intro i j same
  rcases lt_trichotomy i j with less | eq | greater
  · exact False.elim (order.index_unused j (same ▸ order.index_mem_used less))
  · exact eq
  · exact False.elim (order.index_unused i (same.symm ▸ order.index_mem_used greater))

private theorem index_nonnegative_iff (order : GreedyOrder) (n : ℕ) :
    0 ≤ order.term (order.index n) ↔ order.sum n ≤ order.target (order.used n) := by
  refine ⟨fun positive => ?_, order.next_nonnegative⟩
  by_contra! above
  exact (not_le_of_gt (order.next_negative above)) positive

private theorem sum_succ (order : GreedyOrder) (n : ℕ) :
    order.sum (n + 1) = order.sum n + order.term (order.index n) := by
  unfold sum total
  rw [order.used_succ, sum_insert (order.index_unused n), add_comm]

private theorem used_eq_image (order : GreedyOrder) (n : ℕ) : order.used n = (range n).image order.index := by
  induction n with
  | zero => simp [used]
  | succ n ih => rw [order.used_succ, ih, range_add_one, image_insert]

private theorem sum_eq_partialSums (order : GreedyOrder) (n : ℕ) :
    order.sum n = partialSums (order.term ∘ order.index) n := by
  rw [sum, total, order.used_eq_image, sum_image order.index_injective.injOn]
  rfl

private theorem used_eventually_of_fixed_sign (order : GreedyOrder) (N : ℕ) (nonnegative : Bool)
    (fixed : ∀ n ≥ N, (0 ≤ order.term (order.index n)) ↔ nonnegative = true) :
    ∀ k j : ℕ, j < k → ((0 ≤ order.term j) ↔ nonnegative = true) → j ∈ order.used (N + k) := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro j small side
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with earlier | equal
    · exact order.used_monotone (by omega) (ih j earlier side)
    subst j
    by_contra missedLater
    have available : k ∉ order.used (N + k) := fun member => missedLater (order.used_monotone (by omega) member)
    have sign := (fixed (N + k) (Nat.le_add_right N k)).symm.trans (order.index_nonnegative_iff (N + k))
    have best : order.index (N + k) ≤ k := order.next_le_of_branch available (side.trans sign)
    rcases Nat.lt_or_eq_of_le best with earlier | equal
    · have previous := ih _ earlier (fixed (N + k) (Nat.le_add_right N k))
      exact order.index_unused (N + k) previous
    · have selected := order.index_mem_used (show N + k < N + (k + 1) by omega)
      rw [equal] at selected
      exact missedLater selected

private theorem sum_le_of_support {s t : Finset ℕ} {f : ℕ → ℝ} (positive : ∀ i, 0 ≤ f i)
    (vanishes : ∀ i ∈ s, i ∉ t → f i = 0) : ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i := by
  have equal : ∑ i ∈ s ∩ t, f i = ∑ i ∈ s, f i := sum_subset inter_subset_left (by
    intro i inS notBoth
    exact vanishes i inS (fun inT => notBoth (mem_inter.mpr ⟨inS, inT⟩)))
  rw [← equal]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => positive i)

private theorem total_eq_parts (order : GreedyOrder) (used : Finset ℕ) :
    order.total used = (∑ i ∈ used, positivePart order.term i) - (∑ i ∈ used, negativePart order.term i) := by
  simp only [total, ← sum_sub_distrib, ← term_eq_parts]

private theorem exists_above_target (order : GreedyOrder) (N : ℕ) :
    ∃ n ≥ N, order.target (order.used n) < order.sum n := by
  by_contra! fixed
  have nonnegative (n : ℕ) (hn : N ≤ n) : 0 ≤ order.term (order.index n) :=
    (order.index_nonnegative_iff n).mpr (fixed n hn)
  have target (k : ℕ) : order.target (order.used (N + k)) = order.target (order.used N) := by
    induction k with
    | zero => rw [Nat.add_zero]
    | succ k ih =>
      rw [← Nat.add_assoc, order.used_succ, order.target_insert_nonnegative _ _ (nonnegative _ (Nat.le_add_right N k)), ih]
  have negative (k : ℕ) : ∑ i ∈ order.used (N + k), negativePart order.term i =
      ∑ i ∈ order.used N, negativePart order.term i := by
    induction k with
    | zero => rw [Nat.add_zero]
    | succ k ih =>
      rw [← Nat.add_assoc, order.used_succ, sum_insert (order.index_unused (N + k)), negativePart,
        max_eq_right (neg_nonpos.mpr (nonnegative _ (Nat.le_add_right N k))), zero_add, ih]
  obtain ⟨k, large⟩ := order.positiveUnbounded (order.target (order.used N) + ∑ i ∈ order.used N, negativePart order.term i)
  have le : partialSums (positivePart order.term) k ≤ ∑ i ∈ order.used (N + k), positivePart order.term i := by
    apply sum_le_of_support (fun i => le_max_right _ _)
    intro i hi unused
    have neg : order.term i < 0 := by
      by_contra! pos
      apply unused
      exact order.used_eventually_of_fixed_sign N true (fun n hn => iff_of_true (nonnegative n hn) rfl)
        k i (mem_range.mp hi) (iff_of_true pos rfl)
    exact max_eq_right neg.le
  have below := fixed (N + k) (Nat.le_add_right N k)
  rw [sum, order.total_eq_parts, negative, target] at below
  linarith

private theorem exists_at_or_below_target (order : GreedyOrder) (N : ℕ) :
    ∃ n ≥ N, order.sum n ≤ order.target (order.used n) := by
  by_contra! fixed
  have negative (n : ℕ) (hn : N ≤ n) : order.term (order.index n) < 0 := order.next_negative (fixed n hn)
  have positive (k : ℕ) : ∑ i ∈ order.used (N + k), positivePart order.term i =
      ∑ i ∈ order.used N, positivePart order.term i := by
    induction k with
    | zero => rw [Nat.add_zero]
    | succ k ih =>
      rw [← Nat.add_assoc, order.used_succ, sum_insert (order.index_unused (N + k)), positivePart,
        max_eq_right (negative _ (Nat.le_add_right N k)).le, zero_add, ih]
  obtain ⟨k, large⟩ := order.negativeUnbounded ((∑ i ∈ order.used N, positivePart order.term i) - order.target (order.used N))
  have le : partialSums (negativePart order.term) k ≤ ∑ i ∈ order.used (N + k), negativePart order.term i := by
    apply sum_le_of_support (fun i => le_max_right _ _)
    intro i hi unused
    have pos : 0 ≤ order.term i := by
      by_contra! neg
      apply unused
      exact order.used_eventually_of_fixed_sign N false (fun n hn => iff_of_false (not_le_of_gt (negative n hn)) (by decide))
        k i (mem_range.mp hi) (iff_of_false (not_le_of_gt neg) (by decide))
    exact max_eq_right (neg_nonpos.mpr pos)
  have above := fixed (N + k) (Nat.le_add_right N k)
  rw [sum, order.total_eq_parts, positive] at above
  have target := order.target_monotone (order.used_monotone (show N ≤ N + k by omega))
  linarith

private theorem index_surjective (order : GreedyOrder) : Function.Surjective order.index := by
  intro j
  by_contra! missed
  have unused (n : ℕ) : j ∉ order.used n := by
    rw [order.used_eq_image]
    intro member
    obtain ⟨i, _, eq⟩ := mem_image.mp member
    exact missed i eq
  have finite : (order.index ⁻¹' Set.Iic j).Finite := (Set.finite_Iic j).preimage order.index_injective.injOn
  obtain ⟨bound, upper⟩ := finite.bddAbove
  by_cases sign : 0 ≤ order.term j
  · obtain ⟨n, later, below⟩ := order.exists_at_or_below_target (bound + 1)
    have best := order.next_le_of_branch (unused n) (iff_of_true sign below)
    have small : n ≤ bound := upper (show order.index n ≤ j from best)
    omega
  · obtain ⟨n, later, above⟩ := order.exists_above_target (bound + 1)
    have best := order.next_le_of_branch (unused n) (iff_of_false sign above.not_ge)
    have small : n ≤ bound := upper (show order.index n ≤ j from best)
    omega

private theorem eventually_index_ge (order : GreedyOrder) (K : ℕ) : ∃ N, ∀ n ≥ N, K ≤ order.index n := by
  have finite : (order.index ⁻¹' Set.Iic K).Finite := (Set.finite_Iic K).preimage order.index_injective.injOn
  obtain ⟨bound, upper⟩ := finite.bddAbove
  refine ⟨bound + 1, fun n later => ?_⟩
  by_contra! smaller
  have small : n ≤ bound := upper (show order.index n ≤ K from smaller.le)
  omega

private theorem step_stays_close {s x increment ε : ℝ} (direction : (0 ≤ increment) ↔ x ≤ s)
    (close : |x - s| < ε) (small : |increment| < ε) : |x + increment - s| < ε := by
  have ⟨lo, hi⟩ := abs_lt.mp close
  have ⟨jumpLo, jumpHi⟩ := abs_lt.mp small
  apply abs_lt.mpr
  by_cases below : x ≤ s
  · have up := direction.mpr below
    exact ⟨by linarith, by linarith⟩
  · have down : increment < 0 := lt_of_not_ge (mt direction.mp below)
    exact ⟨by linarith [lt_of_not_ge below], by linarith⟩

private theorem sum_converges_to_fixed_target (order : GreedyOrder) {target : ℝ}
    (fixed : ∀ used, order.target used = target) (terms : SequenceConverges order.term 0) :
    SequenceConverges order.sum target := by
  classical
  intro ε positive
  obtain ⟨K, termsSmall⟩ := terms ε positive
  obtain ⟨N, indices⟩ := order.eventually_index_ge K
  have small (n : ℕ) (hn : N ≤ n) : |order.term (order.index n)| < ε :=
    by simpa only [sub_zero] using termsSmall _ (indices n hn)
  obtain ⟨i, afterN, below⟩ := order.exists_at_or_below_target N
  rw [fixed] at below
  obtain ⟨j, afterI, above⟩ := order.exists_above_target (i + 1)
  rw [fixed] at above
  have crossing : ∃ k, i < k ∧ target < order.sum k := ⟨j, afterI, above⟩
  let m := Nat.find crossing
  have first : i < m ∧ target < order.sum m := Nat.find_spec crossing
  have firstLater : i < m := first.1
  have before : order.sum (m - 1) ≤ target := by
    by_contra! wrong
    rcases Nat.lt_or_eq_of_le (show i ≤ m - 1 by omega) with earlier | equal
    · have contradiction : m ≤ m - 1 := Nat.find_min' crossing ⟨earlier, wrong⟩
      omega
    · rw [← equal] at wrong
      exact (not_le_of_gt wrong) below
  have initial : |order.sum m - target| < ε := by
    rw [abs_of_pos (sub_pos.mpr first.2)]
    have jump := (abs_lt.mp (small (m - 1) (by omega))).2
    have step := order.sum_succ (m - 1)
    rw [show m - 1 + 1 = m by omega] at step
    linarith
  have invariant (k : ℕ) : |order.sum (m + k) - target| < ε := by
    induction k with
    | zero => simpa only [Nat.add_zero] using initial
    | succ k ih =>
      rw [← Nat.add_assoc, order.sum_succ]
      apply step_stays_close _ ih (small _ (by omega))
      simpa only [fixed] using order.index_nonnegative_iff (m + k)
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact invariant k

end GreedyOrder

theorem conditional_series_rearrangement_to {a : ℕ → ℝ} {s : ℝ} (converges : SeriesConverges a s)
    (conditional : ¬ ∃ t, SeriesConverges (fun i => |a i|) t) (target : ℝ) :
    ∃ order : ℕ ≃ ℕ, SeriesConverges (a ∘ order) target := by
  obtain ⟨positive, negative⟩ := conditional_parts_unbounded converges conditional
  let order : GreedyOrder := ⟨a, positive, negative, fun _ => target, fun _ _ _ => le_rfl, fun _ _ _ => rfl⟩
  refine ⟨Equiv.ofBijective order.index ⟨order.index_injective, order.index_surjective⟩, ?_⟩
  change SequenceConverges (partialSums (order.term ∘ order.index)) target
  have sums := funext order.sum_eq_partialSums
  rw [← sums]
  exact order.sum_converges_to_fixed_target (fun _ => rfl) (series_terms_converge_to_zero converges)

private noncomputable def negativeCount (a : ℕ → ℝ) (used : Finset ℕ) : ℝ :=
  ((used.filter fun i => a i < 0).card : ℝ)

private theorem negativeCount_monotone (a : ℕ → ℝ) : Monotone (negativeCount a) := by
  intro s t subset
  unfold negativeCount
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ subset))

private theorem negativeCount_insert_nonnegative (a : ℕ → ℝ) (used : Finset ℕ) (i : ℕ) (sign : 0 ≤ a i) :
    negativeCount a (insert i used) = negativeCount a used := by
  simp [negativeCount, filter_insert, not_lt_of_ge sign]

private theorem negativeCount_insert_negative {a : ℕ → ℝ} {used : Finset ℕ} {i : ℕ}
    (unused : i ∉ used) (sign : a i < 0) : negativeCount a (insert i used) = negativeCount a used + 1 := by
  have filtered : i ∉ used.filter (fun i => a i < 0) := fun member => unused (mem_filter.mp member).1
  simp [negativeCount, filter_insert, sign, card_insert_of_notMem filtered]

theorem conditional_series_rearrangement_tends_to_pos_inf {a : ℕ → ℝ} {s : ℝ} (converges : SeriesConverges a s)
    (conditional : ¬ ∃ t, SeriesConverges (fun i => |a i|) t) :
    ∃ order : ℕ ≃ ℕ, Tendsto (partialSums (a ∘ order)) atTop atTop := by
  obtain ⟨positive, negative⟩ := conditional_parts_unbounded converges conditional
  let order : GreedyOrder := ⟨a, positive, negative, negativeCount a,
    negativeCount_monotone a, negativeCount_insert_nonnegative a⟩
  refine ⟨Equiv.ofBijective order.index ⟨order.index_injective, order.index_surjective⟩, ?_⟩
  change Tendsto (partialSums (order.term ∘ order.index)) atTop atTop
  rw [← funext order.sum_eq_partialSums, tendsto_atTop_atTop]
  obtain ⟨B, posB, bound⟩ := convergent_sequence_bounded (series_terms_converge_to_zero converges)
  have counts (k : ℕ) : ∃ n, (k : ℝ) ≤ order.target (order.used n) := by
    induction k with
    | zero => exact ⟨0, by simp [order, GreedyOrder.used, negativeCount]⟩
    | succ k ih =>
      obtain ⟨j, enough⟩ := ih
      obtain ⟨n, later, above⟩ := order.exists_above_target j
      have threshold := order.target_monotone (order.used_monotone later)
      have sign := order.next_negative above
      refine ⟨n + 1, ?_⟩
      rw [order.used_succ]
      change (((k + 1 : ℕ) : ℝ) ≤ negativeCount a (insert (order.index n) (order.used n)))
      rw [negativeCount_insert_negative (order.index_unused n) sign, Nat.cast_succ]
      have h : (k : ℝ) ≤ negativeCount a (order.used n) := enough.trans threshold
      linarith only [h]
  intro M
  obtain ⟨K, large⟩ := exists_nat_gt (M + B)
  obtain ⟨j, threshold⟩ := counts K
  obtain ⟨n, later, above⟩ := order.exists_above_target j
  have targetBound (m : ℕ) (hm : n ≤ m) : M + B ≤ order.target (order.used m) :=
    large.le.trans (threshold.trans (order.target_monotone (order.used_monotone (later.trans hm))))
  have all (k : ℕ) : M ≤ order.sum (n + k) := by
    induction k with
    | zero =>
      rw [Nat.add_zero]
      linarith [targetBound n le_rfl]
    | succ k ih =>
      rw [← Nat.add_assoc, order.sum_succ]
      by_cases below : order.sum (n + k) ≤ order.target (order.used (n + k))
      · exact ih.trans (le_add_of_nonneg_right ((order.index_nonnegative_iff _).mpr below))
      · have lower := (abs_le.mp (bound (order.index (n + k)))).1
        have largeSum := lt_of_not_ge below
        linarith [targetBound (n + k) (Nat.le_add_right n k)]
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact all k

end MathTraverse.Series
