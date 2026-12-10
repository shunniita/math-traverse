module

public import DifferentiationRules
public import Counterexamples.NowhereDifferentiable
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace MathTraverse.TaylorSeries

open Filter MeasureTheory NormedSpace Set
open scoped BigOperators Interval Topology

theorem uniform_limit_continuous {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (continuous : ∀ n, ContinuousOn (f n) s) (limit : TendstoUniformlyOn f g atTop s) : ContinuousOn g s :=
  limit.continuousOn (Frequently.of_forall continuous)

theorem differentiate_uniform_derivative_limit {f d : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b x₀ L : ℝ}
    (anchor : x₀ ∈ Icc a b) (continuous : ∀ n, ContinuousOn (f n) (Icc a b))
    (derivative : ∀ n x, x ∈ Ioo a b → HasDerivAt (f n) (d n x) x)
    (derivativeContinuous : ∀ n, ContinuousOn (d n) (Icc a b))
    (uniform : TendstoUniformlyOn d g atTop (Icc a b))
    (convergesAtAnchor : Tendsto (fun n => f n x₀) atTop (𝓝 L)) :
    ∃ F : ℝ → ℝ, TendstoUniformlyOn f F atTop (Icc a b) ∧ ∀ x ∈ Ioo a b, HasDerivAt F (g x) x := by
  let F := fun x => L + ∫ t in x₀..x, g t
  have gContinuous := uniform_limit_continuous derivativeContinuous uniform
  have uniformly : TendstoUniformlyOn f F atTop (Icc a b) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε positive
    have width : 0 ≤ b - a := sub_nonneg.mpr (anchor.1.trans anchor.2)
    let tolerance := ε / (2 * (b - a + 1))
    have tolerancePositive : 0 < tolerance := by dsimp [tolerance]; positivity
    filter_upwards [Metric.tendsto_nhds.mp convergesAtAnchor (ε / 2) (by positivity),
      Metric.tendstoUniformlyOn_iff.mp uniform tolerance tolerancePositive] with n nearAnchor nearDerivative
    intro x hx
    have intervalSubset := uIcc_subset_Icc anchor hx
    have dIntegrable : IntervalIntegrable (d n) volume x₀ x :=
      ((derivativeContinuous n).mono intervalSubset).intervalIntegrable
    have gIntegrable : IntervalIntegrable g volume x₀ x := (gContinuous.mono intervalSubset).intervalIntegrable
    have integralDerivative : (∫ t in x₀..x, d n t) = f n x - f n x₀ := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right ((continuous n).mono intervalSubset) _ dIntegrable
      intro t ht
      exact (derivative n t ⟨(le_min anchor.1 hx.1).trans_lt ht.1,
        ht.2.trans_le (max_le anchor.2 hx.2)⟩).hasDerivWithinAt
    have integratedError : |∫ t in x₀..x, d n t - g t| ≤ tolerance * (b - a) := by
      have estimate := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := x)
        (C := tolerance) (f := fun t => d n t - g t) (by
          intro t inside
          have close := nearDerivative t (intervalSubset (uIoc_subset_uIcc inside))
          rw [dist_comm, Real.dist_eq] at close
          simpa only [Real.norm_eq_abs] using close.le)
      rw [Real.norm_eq_abs] at estimate
      refine estimate.trans (mul_le_mul_of_nonneg_left ?_ tolerancePositive.le)
      exact abs_le.mpr ⟨by linarith [anchor.2, hx.1], by linarith [anchor.1, hx.2]⟩
    have decomposition : f n x - F x =
        (f n x₀ - L) + ∫ t in x₀..x, d n t - g t := by
      rw [intervalIntegral.integral_sub dIntegrable gIntegrable, integralDerivative]
      dsimp [F]
      ring
    rw [Real.dist_eq] at nearAnchor
    rw [dist_comm, Real.dist_eq, decomposition]
    calc
      _ ≤ |f n x₀ - L| + |∫ t in x₀..x, d n t - g t| := abs_add_le _ _
      _ < ε / 2 + tolerance * (b - a) := add_lt_add_of_lt_of_le nearAnchor integratedError
      _ ≤ ε / 2 + tolerance * (b - a + 1) := by gcongr; linarith
      _ = ε := by
        dsimp [tolerance]
        field_simp [show b - a + 1 ≠ 0 by linarith]
        ring
  refine ⟨F, uniformly, fun x hx => ?_⟩
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (uniform.mono Ioo_subset_Icc_self)
    (Eventually.of_forall derivative) (fun y hy => uniformly.tendsto_at (Ioo_subset_Icc_self hy)) hx

theorem integrate_uniform_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (continuous : ∀ n, ContinuousOn (f n) (uIcc a b)) (limit : TendstoUniformlyOn f g atTop (uIcc a b)) :
    Tendsto (fun n => ∫ x in a..b, f n x) atTop (𝓝 (∫ x in a..b, g x)) :=
  TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn (Eventually.of_forall continuous) limit

theorem uniform_series_comparison {f : ℕ → ℝ → ℝ} {bound : ℕ → ℝ} {s : Set ℝ} (total : Summable bound)
    (estimate : ∀ n x, x ∈ s → |f n x| ≤ bound n) :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, f n x) (fun x => ∑' n, f n x) atTop s :=
  tendstoUniformlyOn_tsum_nat total (fun n x hx => by simpa only [Real.norm_eq_abs] using estimate n x hx)

noncomputable def unitIntervalPowerLimit (x : ℝ) : ℝ := if x = 1 then 1 else 0

theorem powers_pointwise_on_unit_interval (x : ℝ) (inside : x ∈ Icc 0 1) :
    Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 (unitIntervalPowerLimit x)) := by
  rcases inside.2.eq_or_lt with equal | strict
  · simp [equal, unitIntervalPowerLimit]
  · simpa only [unitIntervalPowerLimit, ite_eq_right strict.ne] using
      tendsto_pow_atTop_nhds_zero_of_lt_one inside.1 strict

theorem powers_not_uniform_on_unit_interval :
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n) unitIntervalPowerLimit atTop (Icc 0 1) := by
  intro uniform
  have continuous : ContinuousOn unitIntervalPowerLimit (Icc 0 1) :=
    uniform_limit_continuous (fun n => (continuous_pow n).continuousOn) uniform
  let seq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)
  have below (n : ℕ) : seq n < 1 := sub_lt_self _ (by positivity)
  have inside (n : ℕ) : seq n ∈ Icc 0 1 := by
    refine ⟨sub_nonneg.mpr ?_, (below n).le⟩
    apply (div_le_one (by positivity)).mpr
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have approaches : Tendsto seq atTop (𝓝[Icc (0 : ℝ) 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall inside⟩
    simpa only [seq, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have tendsToOne := (continuous 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp approaches
  have allZero : unitIntervalPowerLimit ∘ seq = fun _ => 0 := by
    funext n
    simp only [Function.comp_apply, unitIntervalPowerLimit, ite_eq_right (below n).ne]
  rw [allZero, unitIntervalPowerLimit, ite_eq_left rfl] at tendsToOne
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds tendsToOne)

theorem taylor_lagrange_remainder {f : ℝ → ℝ} {a x : ℝ} (n : ℕ) (distinct : a ≠ x)
    (smooth : ContDiff ℝ (n + 1) f) :
    ∃ c ∈ uIoo a x, f x = (∑ k ∈ Finset.range (n + 1), iteratedDeriv k f a * (x - a) ^ k / k.factorial) +
      iteratedDeriv (n + 1) f c * (x - a) ^ (n + 1) / (n + 1).factorial := by
  obtain ⟨c, inside, formula⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) distinct smooth.contDiffOn
  refine ⟨c, inside, ?_⟩
  rw [taylor_within_apply] at formula
  apply (sub_eq_iff_eq_add'.mp formula).trans
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have derivative : ContDiffAt ℝ k f a :=
    (smooth.of_le (by exact_mod_cast (Finset.mem_range.mp hk).le)).contDiffAt
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc distinct) derivative (left_mem_uIcc)]
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring

theorem exponential_maclaurin (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact expSeries_div_hasSum_exp x

theorem sine_maclaurin (x : ℝ) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ (2 * n + 1) / (2 * n + 1).factorial) (Real.sin x) :=
  Real.hasSum_sin x

theorem cosine_maclaurin (x : ℝ) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ (2 * n) / (2 * n).factorial) (Real.cos x) :=
  Real.hasSum_cos x

theorem sine_taylor_fifth_error (x : ℝ) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 7 / 5040 := by
  rcases eq_or_ne x 0 with rfl | nonzero
  · norm_num
  · obtain ⟨c, _, expansion⟩ := taylor_lagrange_remainder (f := Real.sin) (a := 0) (x := x)
      6 (Ne.symm nonzero) Real.contDiff_sin
    have remainder : Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120) =
        iteratedDeriv 7 Real.sin c * x ^ 7 / 5040 := by
      norm_num [Finset.sum_range_succ] at expansion ⊢
      linear_combination expansion
    rw [remainder, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : 0 < (5040 : ℝ))]
    calc
      |iteratedDeriv 7 Real.sin c| * |x| ^ 7 / 5040 ≤ 1 * |x| ^ 7 / 5040 := by
        gcongr
        exact Real.abs_iteratedDeriv_sin_le_one _ _
      _ = |x| ^ 7 / 5040 := by rw [one_mul]

theorem sine_three_tenths_approximation :
    |Real.sin (3 / 10) - 29552025 / 100000000| < 44 / 1000000000 := by
  have bound := sine_taylor_fifth_error (3 / 10)
  norm_num at bound ⊢
  exact bound.trans_lt (by norm_num)

theorem weierstrass_example :
    Continuous (NowhereDifferentiable.weierstrass 0.9 7) ∧
      ∀ x, ¬DifferentiableAt ℝ (NowhereDifferentiable.weierstrass 0.9 7) x :=
  ⟨(NowhereDifferentiable.uniformContinuous_weierstrass (by norm_num) _).continuous,
   NowhereDifferentiable.not_differentiableAt_weierstrass_seven⟩

end MathTraverse.TaylorSeries
