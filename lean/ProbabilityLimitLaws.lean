module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.StrongLaw

@[expose] public section
namespace MathTraverse.ProbabilityLimitLaws

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable def sampleMean {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, X k ω) / n

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem sample_mean_memLp (integrableSq : MemLp (X 0) 2 P)
    (sameLaw : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) (n : ℕ) : MemLp (sampleMean X n) 2 P := by
  change MemLp (fun ω => (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) 2 P
  simpa only [div_eq_inv_mul, Finset.sum_apply] using
    (memLp_finsetSum' (Finset.range n) fun i _ => (sameLaw i).memLp_iff.mpr integrableSq).const_mul ((n : ℝ)⁻¹)

theorem sample_mean_moments (integrableSq : MemLp (X 0) 2 P) (independent : iIndepFun X P)
    (sameLaw : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) {n : ℕ} (nonzero : n ≠ 0) :
    P[sampleMean X n] = P[X 0] ∧ variance (sampleMean X n) P = variance (X 0) P / n := by
  have square (i : ℕ) : MemLp (X i) 2 P := (sameLaw i).memLp_iff.mpr integrableSq
  have firstMoment (i : ℕ) : Integrable (X i) P :=
    memLp_one_iff_integrable.mp ((square i).mono_exponent (by norm_num))
  let Y : Ω → ℝ := ∑ i ∈ Finset.range n, X i
  have expectation : P[Y] = (n : ℝ) * P[X 0] := by
    simp only [Y, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => firstMoment i)]
    simp_rw [(sameLaw _).integral_eq]
    simp
  have dispersion : variance Y P = (n : ℝ) * variance (X 0) P := by
    dsimp only [Y]
    rw [IndepFun.variance_sum (fun i _ => square i) (fun _ _ _ _ distinct => independent.indepFun distinct)]
    simp_rw [(sameLaw _).variance_eq]
    simp
  have castNonzero : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr nonzero
  have rewrite : sampleMean X n = fun ω => Y ω / n := by
    funext ω
    simp only [sampleMean, Y, Finset.sum_apply]
  constructor
  · rw [rewrite, integral_div, expectation]
    field_simp [castNonzero]
  · rw [rewrite]
    simp only [div_eq_inv_mul]
    rw [variance_const_mul, dispersion]
    field_simp [castNonzero]

theorem sample_mean_deviation_bound (integrableSq : MemLp (X 0) 2 P) (independent : iIndepFun X P)
    (sameLaw : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) {ε : ℝ} (positive : 0 < ε) {n : ℕ} (nonzero : n ≠ 0) :
    P {ω | ε ≤ |sampleMean X n ω - P[X 0]|} ≤ ENNReal.ofReal ((variance (X 0) P / ε ^ 2) / n) := by
  obtain ⟨mean, dispersion⟩ := sample_mean_moments integrableSq independent sameLaw nonzero
  have chebyshev := meas_ge_le_variance_div_sq (sample_mean_memLp integrableSq sameLaw n) positive
  rwa [mean, dispersion, div_div, mul_comm (n : ℝ) _, ← div_div] at chebyshev

theorem weak_law_of_large_numbers (integrableSq : MemLp (X 0) 2 P) (independent : iIndepFun X P)
    (sameLaw : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) {ε : ℝ} (positive : 0 < ε) :
    Tendsto (fun n : ℕ => P {ω | ε ≤ |sampleMean X n ω - P[X 0]|}) atTop (𝓝 0) := by
  have upper : ∀ᶠ n : ℕ in atTop,
      P {ω | ε ≤ |sampleMean X n ω - P[X 0]|} ≤ ENNReal.ofReal ((variance (X 0) P / ε ^ 2) / n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact sample_mean_deviation_bound integrableSq independent sameLaw positive (Nat.ne_of_gt hn)
  have bound : Tendsto (fun n : ℕ => (variance (X 0) P / ε ^ 2) / n) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop _
  have nonnegative : ∀ᶠ n : ℕ in atTop, 0 ≤ P {ω | ε ≤ |sampleMean X n ω - P[X 0]|} :=
    Eventually.of_forall fun _ => zero_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal bound) nonnegative upper

omit [IsProbabilityMeasure P] in
theorem strong_law_of_large_numbers (integrable : Integrable (X 0) P) (independent : iIndepFun X P)
    (sameLaw : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => sampleMean X n ω) atTop (𝓝 P[X 0]) :=
  strong_law_ae_real X integrable (fun _ _ distinct => independent.indepFun distinct) sameLaw

noncomputable def standardizedSum {Ω : Type*} (X : ℕ → Ω → ℝ) (μ variance : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((Real.sqrt n)⁻¹ * ((∑ k ∈ Finset.range n, X k ω) - n * μ)) / Real.sqrt variance

theorem standardized_sum_eq_sample_mean_difference {Ω : Type*} (X : ℕ → Ω → ℝ) (μ variance : ℝ)
    {n : ℕ} (nonzero : n ≠ 0) (positive : 0 < variance) (ω : Ω) :
    standardizedSum X μ variance n ω = (sampleMean X n ω - μ) / (Real.sqrt variance / Real.sqrt n) := by
  have nPositive : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero nonzero)
  have nRoot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr nPositive
  have vRoot : 0 < Real.sqrt variance := Real.sqrt_pos.mpr positive
  unfold standardizedSum sampleMean
  generalize (n : ℝ) = m at nPositive nRoot ⊢
  have square := Real.sq_sqrt nPositive.le
  generalize Real.sqrt m = r at square nRoot ⊢
  rw [← square]
  field_simp [nRoot.ne', vRoot.ne']

theorem central_limit_theorem {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (normal : HasLaw Y (gaussianReal 0 1) P')
    (integrableSq : MemLp (X 0) 2 P) (positive : 0 < variance (X 0) P)
    (independent : iIndepFun X P) (sameLaw : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution (standardizedSum X P[X 0] (variance (X 0) P)) atTop Y (fun _ => P) P' := by
  let σ := Real.sqrt (variance (X 0) P)
  have σpos : 0 < σ := Real.sqrt_pos.mpr positive
  have scaledLaw := gaussianReal_const_mul normal σ
  have varianceEq : NNReal.mk (σ ^ 2) (sq_nonneg _) = (variance (X 0) P).toNNReal := by
    apply Subtype.ext
    change σ ^ 2 = ((variance (X 0) P).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ positive.le]
    exact Real.sq_sqrt positive.le
  have reparametrized : HasLaw (fun ω => σ * Y ω) (gaussianReal 0 (variance (X 0) P).toNNReal) P' := by
    simpa only [mul_zero, varianceEq, mul_one] using scaledLaw
  have limit := (tendstoInDistribution_inv_sqrt_mul_sum_sub reparametrized integrableSq independent sameLaw)
    |>.continuous_comp (g := fun x : ℝ => x / σ) (by fun_prop)
  have limitVariable : (fun ω => (σ * Y ω) / σ) = Y := by
    funext ω
    field_simp [σpos.ne']
  change TendstoInDistribution (standardizedSum X P[X 0] (variance (X 0) P))
    atTop (fun ω => (σ * Y ω) / σ) (fun _ => P) P' at limit
  rw [limitVariable] at limit
  exact limit

theorem central_limit_on_closed_intervals {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : Ω' → ℝ} (normal : HasLaw Y (gaussianReal 0 1) P')
    (integrableSq : MemLp (X 0) 2 P) (positive : 0 < variance (X 0) P) (independent : iIndepFun X P)
    (sameLaw : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) {a b : ℝ} (ordered : a < b) :
    Tendsto (fun n : ℕ => P.real {ω |
      (sampleMean X n ω - P[X 0]) / (Real.sqrt (variance (X 0) P) / Real.sqrt n) ∈ Icc a b}) atTop
        (𝓝 (1 / Real.sqrt (2 * Real.pi) * ∫ x in a..b, Real.exp (-(x ^ 2) / 2))) := by
  let Z := standardizedSum X P[X 0] (variance (X 0) P)
  have convergence := central_limit_theorem normal integrableSq positive independent sameLaw
  have boundary : P'.map Y (frontier (Icc a b)) = 0 := by
    rw [normal.map_eq, frontier_Icc ordered.le, ← Set.singleton_union]
    let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_union_null (measure_singleton a) (measure_singleton b)
  have intervals := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' convergence.tendsto boundary
  have finalProbability : (P'.map Y).real (Icc a b) = 1 / Real.sqrt (2 * Real.pi) *
      ∫ x in a..b, Real.exp (-(x ^ 2) / 2) := by
    have nonnegative : 0 ≤ ∫ x in Icc a b, gaussianPDFReal 0 1 x :=
      integral_nonneg (gaussianPDFReal_nonneg _ _)
    rw [measureReal_def, normal.map_eq, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal nonnegative, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ordered.le]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, integral_const_mul, one_div]
  have realIntervals : Tendsto (fun n : ℕ => (P.map (Z n)).real (Icc a b)) atTop
      (𝓝 ((P'.map Y).real (Icc a b))) :=
    (ENNReal.tendsto_toReal (measure_ne_top (P'.map Y) _)).comp intervals
  rw [finalProbability] at realIntervals
  apply realIntervals.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have preimage : Z n ⁻¹' Icc a b = {ω |
      (sampleMean X n ω - P[X 0]) / (Real.sqrt (variance (X 0) P) / Real.sqrt n) ∈ Icc a b} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, Z,
      standardized_sum_eq_sample_mean_difference X _ _ (Nat.ne_of_gt hn) positive]
  rw [measureReal_def, Measure.map_apply_of_aemeasurable (convergence.forall_aemeasurable n) measurableSet_Icc]
  change (P (Z n ⁻¹' Icc a b)).toReal = _
  rw [preimage]
  rfl

end MathTraverse.ProbabilityLimitLaws
