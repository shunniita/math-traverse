module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathTraverse.Limits

open Filter Set
open scoped Topology

def SequenceConverges (u : ℕ → ℝ) (limit : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |u n - limit| < ε

theorem sequenceConverges_iff_tendsto {u : ℕ → ℝ} {limit : ℝ} :
    SequenceConverges u limit ↔ Tendsto u atTop (𝓝 limit) := by
  simp only [SequenceConverges, Metric.tendsto_atTop, Real.dist_eq]

theorem reciprocal_succ_converges : SequenceConverges (fun n => 1 / ((n : ℝ) + 1)) 0 := by
  intro ε ε₀
  obtain ⟨N, beyond⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have lower : 1 / ε < (n : ℝ) + 1 := by
    have h : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have pos : 0 < (n : ℝ) + 1 := by positivity
  rw [sub_zero, abs_of_nonneg (div_nonneg zero_le_one pos.le)]
  exact (div_lt_iff₀ pos).mpr (by linarith [(div_lt_iff₀ ε₀).mp lower])

theorem sequence_limit_unique {u : ℕ → ℝ} {a b : ℝ}
    (ha : SequenceConverges u a) (hb : SequenceConverges u b) : a = b := by
  by_contra distinct
  have eps : 0 < |a - b| / 2 := div_pos (abs_pos.mpr (sub_ne_zero.mpr distinct)) (by norm_num)
  obtain ⟨N, hN⟩ := ha _ eps
  obtain ⟨M, hM⟩ := hb _ eps
  let k := max N M
  have triangle := abs_add_le (a - u k) (u k - b)
  rw [show a - u k + (u k - b) = a - b by ring, abs_sub_comm a (u k)] at triangle
  linarith [hN k (le_max_left N M), hM k (le_max_right N M)]

private theorem bound_before (u : ℕ → ℝ) (N : ℕ) : ∃ M : ℝ, ∀ n < N, |u n| ≤ M := by
  induction N with
  | zero => exact ⟨0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ N ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max M |u N|, fun n hn => ?_⟩
    rcases (Nat.lt_succ_iff.mp hn).lt_or_eq with h | rfl
    · exact (hM n h).trans (le_max_left _ _)
    · exact le_max_right _ _

theorem convergent_sequence_bounded {u : ℕ → ℝ} {a : ℝ} (h : SequenceConverges u a) :
    ∃ M > 0, ∀ n, |u n| ≤ M := by
  obtain ⟨N, hN⟩ := h 1 zero_lt_one
  obtain ⟨headBound, head⟩ := bound_before u N
  refine ⟨max headBound (|a| + 1), lt_of_lt_of_le (by positivity) (le_max_right _ _), fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (head n hn).trans (le_max_left _ _)
  · have triangle := abs_add_le (u n - a) a
    rw [sub_add_cancel] at triangle
    exact (show |u n| ≤ |a| + 1 by linarith [hN n hn]).trans (le_max_right _ _)

theorem sequence_limit_arithmetic {u v : ℕ → ℝ} {a b : ℝ}
    (hu : SequenceConverges u a) (hv : SequenceConverges v b) :
    SequenceConverges (fun n => u n + v n) (a + b) ∧
      SequenceConverges (fun n => u n * v n) (a * b) ∧
      (b ≠ 0 → SequenceConverges (fun n => u n / v n) (a / b)) := by
  have h₁ := sequenceConverges_iff_tendsto.mp hu
  have h₂ := sequenceConverges_iff_tendsto.mp hv
  exact ⟨sequenceConverges_iff_tendsto.mpr (h₁.add h₂), sequenceConverges_iff_tendsto.mpr (h₁.mul h₂),
    fun b₀ => sequenceConverges_iff_tendsto.mpr (h₁.div h₂ b₀)⟩

theorem sequence_limit_order {u v : ℕ → ℝ} {a b : ℝ} (hu : SequenceConverges u a)
    (hv : SequenceConverges v b) (ordered : ∀ n, u n ≤ v n) : a ≤ b := by
  by_contra! h
  have eps : 0 < (a - b) / 2 := by linarith
  obtain ⟨N, hN⟩ := hu _ eps
  obtain ⟨M, hM⟩ := hv _ eps
  have lo := (abs_lt.mp (hN _ (le_max_left N M))).1
  have hi := (abs_lt.mp (hM _ (le_max_right N M))).2
  linarith [ordered (max N M)]

theorem sequence_squeeze {u v w : ℕ → ℝ} {limit : ℝ}
    (hu : SequenceConverges u limit) (hw : SequenceConverges w limit)
    (lo : ∀ n, u n ≤ v n) (hi : ∀ n, v n ≤ w n) : SequenceConverges v limit := by
  intro ε ε₀
  obtain ⟨N, hN⟩ := hu ε ε₀
  obtain ⟨M, hM⟩ := hw ε ε₀
  refine ⟨max N M, fun n hn => abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith [(abs_lt.mp (hN n ((le_max_left _ _).trans hn))).1, lo n]
  · linarith [(abs_lt.mp (hM n ((le_max_right _ _).trans hn))).2, hi n]

theorem monotone_sequence_converges_to_sup {u : ℕ → ℝ}
    (mono : Monotone u) (bounded : BddAbove (range u)) : SequenceConverges u (sSup (range u)) := by
  intro ε ε₀
  have least := isLUB_csSup (range_nonempty u) bounded
  have less : sSup (range u) - ε < sSup (range u) := sub_lt_self _ ε₀
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_lt_csSup (range_nonempty u) less
  refine ⟨N, fun n hn => abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith [mono hn]
  · linarith [least.1 (mem_range_self n)]

theorem antitone_sequence_converges_to_inf {u : ℕ → ℝ}
    (anti : Antitone u) (bounded : BddBelow (range u)) : SequenceConverges u (sInf (range u)) :=
  sequenceConverges_iff_tendsto.mpr (tendsto_atTop_ciInf anti bounded)

theorem nested_intervals_converge {a b : ℕ → ℝ} (nonempty : ∀ n, a n ≤ b n)
    (nested : ∀ n, Icc (a (n + 1)) (b (n + 1)) ⊆ Icc (a n) (b n))
    (shrinks : SequenceConverges (fun n => b n - a n) 0) :
    ∃! c, (∀ n, c ∈ Icc (a n) (b n)) ∧ SequenceConverges a c ∧ SequenceConverges b c := by
  have lower : Monotone a := monotone_nat_of_le_succ fun n =>
    (nested n ⟨le_rfl, nonempty _⟩).1
  have upper : Antitone b := antitone_nat_of_succ_le fun n =>
    (nested n ⟨nonempty _, le_rfl⟩).2
  have cross (i j : ℕ) : a i ≤ b j :=
    (lower (le_max_left i j)).trans ((nonempty _).trans (upper (le_max_right i j)))
  have rangeBound : BddAbove (range a) := ⟨b 0, fun _ ⟨n, eq⟩ => eq ▸ cross n 0⟩
  let c := sSup (range a)
  have inside (n : ℕ) : c ∈ Icc (a n) (b n) :=
    ⟨le_csSup rangeBound (mem_range_self n), csSup_le (range_nonempty a) (fun _ ⟨i, eq⟩ => eq ▸ cross i n)⟩
  have aLimit := monotone_sequence_converges_to_sup lower rangeBound
  have bLimit : SequenceConverges b c := by
    have h := (sequence_limit_arithmetic aLimit shrinks).1
    simpa only [add_zero, add_sub_cancel] using h
  refine ⟨c, ⟨inside, aLimit, bLimit⟩, fun d hd => ?_⟩
  exact sequence_limit_unique hd.2.1 aLimit

theorem bounded_sequence_has_convergent_subsequence {u : ℕ → ℝ} {a b : ℝ}
    (bounded : ∀ n, u n ∈ Icc a b) :
    ∃ c ∈ Icc a b, ∃ indices : ℕ → ℕ, StrictMono indices ∧ SequenceConverges (u ∘ indices) c := by
  obtain ⟨c, hc, indices, increasing, limit⟩ := isCompact_Icc.isSeqCompact bounded
  exact ⟨c, hc, indices, increasing, sequenceConverges_iff_tendsto.mpr limit⟩

def SequenceCauchy (u : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |u m - u n| < ε

theorem sequenceCauchy_iff_converges (u : ℕ → ℝ) :
    SequenceCauchy u ↔ ∃ c, SequenceConverges u c := by
  have equivalent : CauchySeq u ↔ SequenceCauchy u := by
    simp only [Metric.cauchySeq_iff, Real.dist_eq, SequenceCauchy]
  constructor
  · intro h
    obtain ⟨c, limit⟩ := cauchySeq_tendsto_of_complete (equivalent.mpr h)
    exact ⟨c, sequenceConverges_iff_tendsto.mpr limit⟩
  · intro ⟨c, limit⟩
    exact equivalent.mp (sequenceConverges_iff_tendsto.mp limit).cauchySeq

end MathTraverse.Limits
