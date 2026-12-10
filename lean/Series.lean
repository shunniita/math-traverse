module

public import Limits
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace MathTraverse.Series

open Filter Finset MathTraverse.Limits
open scoped Topology

noncomputable def partialSums (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, a k

def SeriesConverges (a : ℕ → ℝ) (sum : ℝ) : Prop := SequenceConverges (partialSums a) sum

theorem series_terms_converge_to_zero {a : ℕ → ℝ} {sum : ℝ} (h : SeriesConverges a sum) :
    SequenceConverges a 0 := by
  have tail : SequenceConverges (fun n => partialSums a (n + 1)) sum := by
    intro ε ε₀
    obtain ⟨N, close⟩ := h ε ε₀
    exact ⟨N, fun n hn => close (n + 1) (hn.trans (Nat.le_succ n))⟩
  have difference := (sequenceConverges_iff_tendsto.mp tail).sub (sequenceConverges_iff_tendsto.mp h)
  apply sequenceConverges_iff_tendsto.mpr
  simpa only [partialSums, sum_range_succ, add_sub_cancel_left, sub_self] using difference

theorem geometric_series_has_sum {r : ℝ} (small : |r| < 1) :
    SeriesConverges (fun n => r ^ n) (1 / (1 - r)) := by
  apply sequenceConverges_iff_tendsto.mpr
  change Tendsto (fun n => ∑ i ∈ range n, r ^ i) atTop (𝓝 (1 / (1 - r)))
  simpa only [one_div] using
    (hasSum_geometric_of_norm_lt_one (by simpa only [Real.norm_eq_abs] using small)).tendsto_sum_nat

theorem geometric_series_diverges {r : ℝ} (large : 1 ≤ |r|) :
    ¬ ∃ sum, SeriesConverges (fun n => r ^ n) sum := by
  intro ⟨sum, h⟩
  obtain ⟨N, tail⟩ := series_terms_converge_to_zero h 1 zero_lt_one
  have near := tail N le_rfl
  rw [sub_zero, abs_pow] at near
  exact (not_lt_of_ge (one_le_pow₀ large)) near

theorem series_comparison {a b : ℕ → ℝ} {sum : ℝ} (nonnegative : ∀ n, 0 ≤ a n)
    (le : ∀ n, a n ≤ b n) (converges : SeriesConverges b sum) :
    ∃ limit, SeriesConverges a limit := by
  obtain ⟨M, _, bound⟩ := convergent_sequence_bounded converges
  have monotone : Monotone (partialSums a) := monotone_nat_of_le_succ fun n => by
    rw [partialSums, partialSums, sum_range_succ]
    exact le_add_of_nonneg_right (nonnegative n)
  have below (n : ℕ) : partialSums a n ≤ M :=
    (sum_le_sum fun i _ => le i).trans ((le_abs_self _).trans (bound n))
  exact ⟨_, monotone_sequence_converges_to_sup monotone ⟨M, fun _ ⟨n, he⟩ => he ▸ below n⟩⟩

private theorem real_ratio_tendsto {a : ℕ → ℝ} {r : ℝ} (positive : ∀ n, 0 < a n)
    (ratio : SequenceConverges (fun n => a (n + 1) / a n) r) :
    Tendsto (fun n => ‖a (n + 1)‖ / ‖a n‖) atTop (𝓝 r) := by
  have eq : (fun n => ‖a (n + 1)‖ / ‖a n‖) = (fun n => a (n + 1) / a n) := by
    funext n
    simp only [Real.norm_eq_abs, abs_of_pos (positive n), abs_of_pos (positive (n + 1))]
  rw [eq]
  exact sequenceConverges_iff_tendsto.mp ratio

theorem ratio_test_convergence {a : ℕ → ℝ} {r : ℝ} (positive : ∀ n, 0 < a n)
    (ratio : SequenceConverges (fun n => a (n + 1) / a n) r) (less : r < 1) :
    ∃ sum, SeriesConverges a sum := by
  obtain ⟨sum, h⟩ := summable_of_ratio_test_tendsto_lt_one less (Eventually.of_forall fun n => (positive n).ne')
    (real_ratio_tendsto positive ratio)
  exact ⟨sum, sequenceConverges_iff_tendsto.mpr h.tendsto_sum_nat⟩

theorem ratio_test_divergence {a : ℕ → ℝ} {r : ℝ} (positive : ∀ n, 0 < a n)
    (ratio : SequenceConverges (fun n => a (n + 1) / a n) r) (greater : 1 < r) :
    ¬ ∃ sum, SeriesConverges a sum := by
  intro ⟨sum, h⟩
  have summable : Summable a := ⟨sum, (hasSum_iff_tendsto_nat_of_nonneg (fun n => (positive n).le) sum).mpr
    (sequenceConverges_iff_tendsto.mp h)⟩
  exact not_summable_of_ratio_test_tendsto_gt_one greater (real_ratio_tendsto positive ratio) summable

private theorem summable_norm_of_absolute_convergence {a : ℕ → ℝ} {sum : ℝ}
    (absolute : SeriesConverges (fun n => |a n|) sum) : Summable (fun n => ‖a n‖) := by
  rw [show (fun n => ‖a n‖) = (fun n => |a n|) from funext fun _ => Real.norm_eq_abs _]
  exact ⟨sum, (hasSum_iff_tendsto_nat_of_nonneg (fun n => abs_nonneg (a n)) sum).mpr
    (sequenceConverges_iff_tendsto.mp absolute)⟩

theorem absolute_series_converges {a : ℕ → ℝ} {sum : ℝ} (absolute : SeriesConverges (fun n => |a n|) sum) :
    ∃ limit, SeriesConverges a limit := by
  obtain ⟨limit, h⟩ := (summable_norm_of_absolute_convergence absolute).of_norm
  exact ⟨limit, sequenceConverges_iff_tendsto.mpr h.tendsto_sum_nat⟩

theorem absolute_series_rearrangement {a : ℕ → ℝ} {sum absSum : ℝ}
    (absolute : SeriesConverges (fun n => |a n|) absSum) (converges : SeriesConverges a sum)
    (order : ℕ ≃ ℕ) : SeriesConverges (a ∘ order) sum := by
  have h := (hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_of_absolute_convergence absolute)).mpr
    (sequenceConverges_iff_tendsto.mp converges)
  exact sequenceConverges_iff_tendsto.mpr ((order.hasSum_iff.mpr h).tendsto_sum_nat)

noncomputable def harmonicTerm (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem harmonic_dyadic_lower (k : ℕ) : 1 + (k : ℝ) / 2 ≤ partialSums harmonicTerm (2 ^ k) := by
  induction k with
  | zero => simp [partialSums, harmonicTerm]
  | succ k ih =>
    let count : ℕ := 2 ^ k
    have count_pos : (0 : ℝ) < count := by dsimp only [count]; positivity
    have block : (1 : ℝ) / 2 ≤ ∑ i ∈ range count, harmonicTerm (count + i) := by
      have lower (i : ℕ) (hi : i ∈ range count) : 1 / (2 * (count : ℝ)) ≤ harmonicTerm (count + i) := by
        have cast : (i : ℝ) + 1 ≤ count := by
          exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
        unfold harmonicTerm
        push_cast
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      calc
        _ = ∑ _ ∈ range count, (1 : ℝ) / (2 * (count : ℝ)) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          field_simp
        _ ≤ _ := sum_le_sum lower
    change 1 + (k : ℝ) / 2 ≤ partialSums harmonicTerm count at ih
    rw [pow_succ, Nat.mul_two]
    change 1 + ((k + 1 : ℕ) : ℝ) / 2 ≤ ∑ i ∈ range (count + count), harmonicTerm i
    rw [sum_range_add]
    change _ ≤ partialSums harmonicTerm count + _
    push_cast
    linarith

theorem harmonic_series_diverges : ¬ ∃ sum, SeriesConverges harmonicTerm sum := by
  intro ⟨sum, h⟩
  obtain ⟨M, _, bound⟩ := convergent_sequence_bounded h
  obtain ⟨k, larger⟩ := exists_nat_gt (2 * M)
  have largerSum := harmonic_dyadic_lower k
  exact (not_lt_of_ge ((le_abs_self _).trans (bound (2 ^ k)))) (by linarith)

theorem alternating_harmonic_is_conditionally_convergent :
    let a (n : ℕ) := (-1 : ℝ) ^ n * harmonicTerm n
    (∃ sum, SeriesConverges a sum) ∧ ¬ ∃ sum, SeriesConverges (fun n => |a n|) sum := by
  have decreasing : Antitone harmonicTerm := fun m n h => by
    have hcast : (m : ℝ) ≤ n := Nat.cast_le.mpr h
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have reciprocal := sequenceConverges_iff_tendsto.mp reciprocal_succ_converges
  obtain ⟨sum, limit⟩ := decreasing.tendsto_alternating_series_of_tendsto_zero reciprocal
  constructor
  · refine ⟨sum, sequenceConverges_iff_tendsto.mpr ?_⟩
    change Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * harmonicTerm i) atTop (𝓝 sum)
    simpa only [mul_comm] using limit
  · intro ⟨limit, h⟩
    have nonnegative (n : ℕ) : 0 ≤ harmonicTerm n := by unfold harmonicTerm; positivity
    exact harmonic_series_diverges ⟨limit, by
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (nonnegative _)] using h⟩

end MathTraverse.Series
