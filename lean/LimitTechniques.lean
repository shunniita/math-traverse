module

public import IntegralCalculus
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
namespace MathTraverse.LimitTechniques

open Filter Function MeasureTheory Set
open MathTraverse.IntegralCalculus
open scoped NNReal Topology

theorem lhopital_zero_from_right {f g f' g' : ℝ → ℝ} {a L : ℝ}
    (df : ∀ᶠ x in 𝓝[>] a, HasDerivAt f (f' x) x)
    (dg : ∀ᶠ x in 𝓝[>] a, HasDerivAt g (g' x) x)
    (nonzero : ∀ᶠ x in 𝓝[>] a, g' x ≠ 0)
    (fZero : Tendsto f (𝓝[>] a) (𝓝 0)) (gZero : Tendsto g (𝓝[>] a) (𝓝 0))
    (derivativeRatio : Tendsto (fun x => f' x / g' x) (𝓝[>] a) (𝓝 L)) :
    Tendsto (fun x => f x / g x) (𝓝[>] a) (𝓝 L) :=
  HasDerivAt.lhopital_zero_nhdsGT df dg nonzero fZero gZero derivativeRatio

theorem stolz_cesaro {a b : ℕ → ℝ} {L : ℝ} (increasing : StrictMono b) (unbounded : Tendsto b atTop atTop)
    (differences : Tendsto (fun n => (a (n + 1) - a n) / (b (n + 1) - b n)) atTop (𝓝 L)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at differences
  rw [Metric.tendsto_nhds]
  intro ε positive
  let δ := ε / 2
  have δpos : 0 < δ := half_pos positive
  obtain ⟨N, near⟩ := differences δ δpos
  have increment (n : ℕ) (large : N ≤ n) :
      (L - δ) * (b (n + 1) - b n) ≤ a (n + 1) - a n ∧
        a (n + 1) - a n ≤ (L + δ) * (b (n + 1) - b n) := by
    have differencePos := sub_pos.mpr (increasing (Nat.lt_succ_self n))
    have sides := abs_lt.mp (by simpa only [Real.dist_eq] using near n large)
    exact ⟨(le_div_iff₀ differencePos).mp (by linarith only [sides.1]),
      (div_le_iff₀ differencePos).mp (by linarith only [sides.2])⟩
  have cumulative (m : ℕ) (large : N ≤ m) :
      (L - δ) * (b m - b N) ≤ a m - a N ∧ a m - a N ≤ (L + δ) * (b m - b N) := by
    induction m, large using Nat.le_induction with
    | base => simp
    | succ m large ih =>
      obtain ⟨lower, upper⟩ := increment m large
      exact ⟨by linarith only [ih.1, lower], by linarith only [ih.2, upper]⟩
  let lowerConstant := a N - (L - δ) * b N
  let upperConstant := a N - (L + δ) * b N
  have lowerError := (Metric.tendsto_nhds.mp (unbounded.const_div_atTop lowerConstant)) δ δpos
  have upperError := (Metric.tendsto_nhds.mp (unbounded.const_div_atTop upperConstant)) δ δpos
  filter_upwards [eventually_ge_atTop N, (tendsto_atTop.1 unbounded) 1, lowerError, upperError] with m large above lo hi
  have bPositive : 0 < b m := zero_lt_one.trans_le above
  obtain ⟨lower, upper⟩ := cumulative m large
  have lowerBound : L - δ + lowerConstant / b m ≤ a m / b m := by
    apply (le_div_iff₀ bPositive).mpr
    rw [add_mul, div_mul_cancel₀ _ bPositive.ne']
    dsimp only [lowerConstant]
    linarith only [lower]
  have upperBound : a m / b m ≤ L + δ + upperConstant / b m := by
    apply (div_le_iff₀ bPositive).mpr
    rw [add_mul, div_mul_cancel₀ _ bPositive.ne']
    dsimp only [upperConstant]
    linarith only [upper]
  rw [Real.dist_eq]
  have low := (abs_lt.mp (by simpa only [Real.dist_eq, sub_zero] using lo)).1
  have high := (abs_lt.mp (by simpa only [Real.dist_eq, sub_zero] using hi)).2
  dsimp only [δ] at lowerBound upperBound low high
  exact abs_lt.mpr ⟨by linarith only [lowerBound, low], by linarith only [upperBound, high]⟩

theorem cesaro_mean {a : ℕ → ℝ} {L : ℝ} (converges : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, a k) / (n : ℝ)) atTop (𝓝 L) := by
  simpa only [div_eq_inv_mul] using converges.cesaro

theorem contraction_on_closed_interval {f f' : ℝ → ℝ} {a b : ℝ} {K : ℝ≥0} (ordered : a ≤ b)
    (maps : MapsTo f (Icc a b) (Icc a b)) (contracting : K < 1) (continuous : ContinuousOn f (Icc a b))
    (derivative : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (bounded : ∀ x ∈ Ioo a b, |f' x| ≤ K) :
    ∃ p ∈ Icc a b, IsFixedPt f p ∧ (∀ q ∈ Icc a b, IsFixedPt f q → q = p) ∧
      ∀ x ∈ Icc a b, Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 p) ∧
        ∀ n : ℕ, |f^[n] x - p| ≤ (K : ℝ) ^ n * |x - p| := by
  have lipschitz {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      |f x - f y| ≤ (K : ℝ) * |x - y| :=
    Derivatives.derivative_bound_gives_lipschitz continuous derivative bounded hy hx
  have restricts : ContractingWith K (maps.restrict f (Icc a b) (Icc a b)) :=
    ⟨contracting, LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [Subtype.dist_eq, MapsTo.val_restrict_apply, Real.dist_eq] using lipschitz x.property y.property⟩
  obtain ⟨p, inside, fixed, _, _⟩ := ContractingWith.exists_fixedPoint' isClosed_Icc.isComplete maps restricts
    (left_mem_Icc.mpr ordered) (edist_ne_top _ _)
  have unique (q : ℝ) (hq : q ∈ Icc a b) (fixedQ : IsFixedPt f q) : q = p := by
    have bound := lipschitz hq inside
    rw [show f q = q from fixedQ, show f p = p from fixed] at bound
    by_contra distinct
    have product := mul_pos (sub_pos.mpr (show (K : ℝ) < 1 from contracting)) (abs_pos.mpr (sub_ne_zero.mpr distinct))
    linarith only [bound, product]
  refine ⟨p, inside, fixed, unique, fun x hx => ?_⟩
  obtain ⟨q, qInside, qFixed, convergence, _⟩ :=
    ContractingWith.exists_fixedPoint' isClosed_Icc.isComplete maps restricts hx (edist_ne_top _ _)
  rw [unique q qInside qFixed] at convergence
  refine ⟨convergence, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have next := lipschitz (maps.iterate n hx) inside
    rw [show f p = p from fixed] at next
    rw [Function.iterate_succ_apply', pow_succ, mul_comm _ (K : ℝ), mul_assoc]
    exact next.trans (mul_le_mul_of_nonneg_left ih K.prop)

theorem equal_grid_riemann_sum {f : ℝ → ℝ} (continuous : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, f (((k : ℝ) + 1) / n)) / n)
      atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε positive
  obtain ⟨δ, δpos, approximation⟩ := tagged_sums_approximate_continuous_integral continuous (half_pos positive)
  have meshes := (Metric.tendsto_nhds.mp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))) δ δpos
  filter_upwards [eventually_ge_atTop 1, meshes] with n nNonzero mesh
  have nPositive : (0 : ℝ) < n := Nat.cast_pos.mpr nNonzero
  let pt (i : ℕ) : ℝ := (i : ℝ) / n
  have monotone : Monotone pt := fun _ _ le => div_le_div_of_nonneg_right (Nat.cast_le.mpr le) nPositive.le
  let grid : Partition 0 1 := ⟨n, pt, monotone, by simp [pt], div_self nPositive.ne'⟩
  have width (i : ℕ) : grid.width i = 1 / (n : ℝ) := by
    change (↑(i + 1) : ℝ) / n - (i : ℝ) / n = _
    rw [← sub_div, Nat.cast_succ, add_sub_cancel_left]
  have small (i : ℕ) (_ : i < grid.count) : grid.width i < δ := by
    rw [width]
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg zero_le_one nPositive.le)] using mesh
  have tag (i : ℕ) (_ : i < grid.count) : pt (i + 1) ∈ Icc (grid.point i) (grid.point (i + 1)) :=
    ⟨monotone (Nat.le_succ i), le_rfl⟩
  have error := approximation grid (fun i => pt (i + 1)) small tag
  have sumEq : taggedSum f grid (fun i => pt (i + 1)) =
      (∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n)) / n := by
    unfold taggedSum
    simp_rw [width]
    rw [← Finset.sum_mul]
    simp only [pt, grid, Nat.cast_succ, div_eq_mul_inv, one_mul]
  rw [sumEq, sub_zero, mul_one, abs_sub_comm] at error
  rw [Real.dist_eq]
  exact error.trans_lt (half_lt_self positive)

end MathTraverse.LimitTechniques
