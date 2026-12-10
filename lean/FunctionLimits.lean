module

public import Limits
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace MathTraverse.Limits

open Filter Set
open scoped Topology

def FunctionLimit (domain : Set ℝ) (f : ℝ → ℝ) (point limit : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ domain, 0 < |x - point| → |x - point| < δ → |f x - limit| < ε

theorem functionLimit_iff_tendsto {domain : Set ℝ} {f : ℝ → ℝ} {point limit : ℝ} :
    FunctionLimit domain f point limit ↔ Tendsto f (𝓝[domain \ {point}] point) (𝓝 limit) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [FunctionLimit, Real.dist_eq, Set.mem_sdiff, mem_singleton_iff, abs_pos, sub_ne_zero, and_imp]

theorem functionLimit_iff_sequences {domain : Set ℝ} {f : ℝ → ℝ} {point limit : ℝ} :
    FunctionLimit domain f point limit ↔
      ∀ u : ℕ → ℝ, (∀ n, u n ∈ domain ∧ u n ≠ point) →
        SequenceConverges u point → SequenceConverges (f ∘ u) limit := by
  constructor
  · intro lim u inside seq ε ε₀
    obtain ⟨δ, δ₀, close⟩ := lim ε ε₀
    obtain ⟨N, hN⟩ := seq δ δ₀
    exact ⟨N, fun n hn => close (u n) (inside n).1 (abs_pos.mpr (sub_ne_zero.mpr (inside n).2)) (hN n hn)⟩
  · intro h
    by_contra failure
    unfold FunctionLimit at failure
    push Not at failure
    obtain ⟨ε, ε₀, missed⟩ := failure
    choose u inside positive close far using fun n : ℕ =>
      missed (1 / ((n : ℝ) + 1)) (by positivity)
    have tends : SequenceConverges u point := by
      intro δ δ₀
      obtain ⟨N, tail⟩ := reciprocal_succ_converges δ δ₀
      refine ⟨N, fun n hn => (close n).trans ?_⟩
      simpa only [sub_zero, abs_of_nonneg (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))] using tail n hn
    have contrad := h u (fun n => ⟨inside n, sub_ne_zero.mp (abs_pos.mp (positive n))⟩) tends
    obtain ⟨N, tail⟩ := contrad ε ε₀
    exact (not_lt_of_ge (far N)) (tail N le_rfl)

theorem continuousWithinAt_iff_puncturedLimit {domain : Set ℝ} {f : ℝ → ℝ} {a : ℝ} :
    ContinuousWithinAt f domain a ↔ FunctionLimit domain f a (f a) := by
  rw [Metric.continuousWithinAt_iff]
  constructor
  · intro h ε ε₀
    obtain ⟨δ, δ₀, close⟩ := h ε ε₀
    exact ⟨δ, δ₀, fun x hx _ near => by simpa only [Real.dist_eq] using close hx (by rwa [Real.dist_eq])⟩
  · intro h ε ε₀
    obtain ⟨δ, δ₀, close⟩ := h ε ε₀
    refine ⟨δ, δ₀, fun x hx near => ?_⟩
    rcases eq_or_ne x a with rfl | distinct
    · rwa [dist_self]
    · rw [Real.dist_eq] at near ⊢
      exact close x hx (abs_pos.mpr (sub_ne_zero.mpr distinct)) near

theorem continuous_preserves_sequence_limit {domain : Set ℝ} {f : ℝ → ℝ} {u : ℕ → ℝ} {a : ℝ}
    (continuous : ContinuousWithinAt f domain a) (inside : ∀ n, u n ∈ domain)
    (converges : SequenceConverges u a) : SequenceConverges (f ∘ u) (f a) := by
  have inner : Tendsto u atTop (𝓝[domain] a) := tendsto_nhdsWithin_iff.mpr
    ⟨sequenceConverges_iff_tendsto.mp converges, Eventually.of_forall inside⟩
  exact sequenceConverges_iff_tendsto.mpr (continuous.tendsto.comp inner)

private noncomputable def bisect (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (p.1 + p.2) / 2
  if f mid < 0 then (mid, p.2) else (p.1, mid)

private noncomputable def bisections (f : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 => bisect f (bisections f a b n)

private theorem bisect_bounds (f : ℝ → ℝ) (p : ℝ × ℝ) (ordered : p.1 ≤ p.2)
    (lo : f p.1 ≤ 0) (hi : 0 ≤ f p.2) :
    let q := bisect f p
    p.1 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ p.2 ∧ f q.1 ≤ 0 ∧ 0 ≤ f q.2 ∧
      q.2 - q.1 = (p.2 - p.1) / 2 := by
  unfold bisect
  dsimp only
  split
  · rename_i midNegative
    exact ⟨by dsimp; linarith, by dsimp; linarith, le_rfl, midNegative.le, hi, by dsimp; ring⟩
  · rename_i midNonnegative
    exact ⟨le_rfl, by dsimp; linarith, by dsimp; linarith, lo, le_of_not_gt midNonnegative, by dsimp; ring⟩

theorem intermediate_value_zero_by_bisection {f : ℝ → ℝ} {a b : ℝ} (ordered : a ≤ b)
    (continuous : ContinuousOn f (Icc a b)) (negative : f a < 0) (positive : 0 < f b) :
    ∃ c ∈ Ioo a b, f c = 0 := by
  let lo (n : ℕ) := (bisections f a b n).1
  let hi (n : ℕ) := (bisections f a b n).2
  have invariant (n : ℕ) : lo n ≤ hi n ∧ f (lo n) ≤ 0 ∧ 0 ≤ f (hi n) := by
    induction n with
    | zero => exact ⟨ordered, negative.le, positive.le⟩
    | succ n ih =>
      have h := bisect_bounds f (bisections f a b n) ih.1 ih.2.1 ih.2.2
      exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have step (n : ℕ) := bisect_bounds f (bisections f a b n) (invariant n).1 (invariant n).2.1 (invariant n).2.2
  have nested (n : ℕ) : Icc (lo (n + 1)) (hi (n + 1)) ⊆ Icc (lo n) (hi n) := fun _ hx =>
    ⟨(step n).1.trans hx.1, hx.2.trans (step n).2.2.1⟩
  have inside (n : ℕ) : Icc (lo n) (hi n) ⊆ Icc a b := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih => exact (nested n).trans ih
  have width (n : ℕ) : hi n - lo n = (b - a) * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp [lo, hi, bisections]
    | succ n ih =>
      calc
        _ = (hi n - lo n) / 2 := (step n).2.2.2.2.2
        _ = _ := by rw [ih, pow_succ]; ring
  have limit : SequenceConverges (fun n => hi n - lo n) 0 := by
    have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [sequenceConverges_iff_tendsto, show (fun n => hi n - lo n) = (fun n => (b - a) * (1 / 2 : ℝ) ^ n) from
      funext width]
    simpa only [mul_zero] using decay.const_mul (b - a)
  obtain ⟨c, ⟨common, lc, hc⟩, _⟩ := nested_intervals_converge (fun n => (invariant n).1) nested limit
  have cIn : c ∈ Icc a b := inside 0 (common 0)
  have imagesLo := continuous_preserves_sequence_limit (continuous c cIn)
    (fun n => inside n ⟨le_rfl, (invariant n).1⟩) lc
  have imagesHi := continuous_preserves_sequence_limit (continuous c cIn)
    (fun n => inside n ⟨(invariant n).1, le_rfl⟩) hc
  have zeroSeq : SequenceConverges (fun _ => 0) 0 := sequenceConverges_iff_tendsto.mpr tendsto_const_nhds
  have eq : f c = 0 := le_antisymm (sequence_limit_order imagesLo zeroSeq (fun n => (invariant n).2.1))
    (sequence_limit_order zeroSeq imagesHi (fun n => (invariant n).2.2))
  have notA : a ≠ c := by intro equal; rw [← equal] at eq; linarith
  have notB : c ≠ b := by intro equal; rw [equal] at eq; linarith
  exact ⟨c, ⟨lt_of_le_of_ne cIn.1 notA, lt_of_le_of_ne cIn.2 notB⟩, eq⟩

theorem intermediate_value_on_closed_interval {f : ℝ → ℝ} {a b y : ℝ} (ordered : a ≤ b)
    (continuous : ContinuousOn f (Icc a b)) (lower : f a ≤ y) (upper : y ≤ f b) :
    ∃ c ∈ Icc a b, f c = y := by
  rcases lower.lt_or_eq with low | equal
  · rcases upper.lt_or_eq with high | equal
    · obtain ⟨c, inside, value⟩ := intermediate_value_zero_by_bisection ordered
        (continuous.sub continuousOn_const) (sub_neg.mpr low) (sub_pos.mpr high)
      exact ⟨c, ⟨inside.1.le, inside.2.le⟩, sub_eq_zero.mp value⟩
    · exact ⟨b, ⟨ordered, le_rfl⟩, equal.symm⟩
  · exact ⟨a, ⟨le_rfl, ordered⟩, equal⟩

theorem continuous_on_closed_interval_has_extrema {f : ℝ → ℝ} {a b : ℝ} (ordered : a ≤ b)
    (continuous : ContinuousOn f (Icc a b)) :
    (∃ lo ∈ Icc a b, ∀ x ∈ Icc a b, f lo ≤ f x) ∧
      (∃ hi ∈ Icc a b, ∀ x ∈ Icc a b, f x ≤ f hi) := by
  have nonempty : (Icc a b).Nonempty := ⟨a, le_rfl, ordered⟩
  obtain ⟨lo, loIn, minimum⟩ := isCompact_Icc.exists_isMinOn nonempty continuous
  obtain ⟨hi, hiIn, maximum⟩ := isCompact_Icc.exists_isMaxOn nonempty continuous
  exact ⟨⟨lo, loIn, fun x hx => minimum hx⟩, ⟨hi, hiIn, fun x hx => maximum hx⟩⟩

end MathTraverse.Limits
