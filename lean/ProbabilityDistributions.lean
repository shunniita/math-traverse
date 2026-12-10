module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

@[expose] public section
namespace MathTraverse.ProbabilityDistributions

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

theorem distribution_function (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ x, cdf μ x = μ.real (Iic x)) ∧ Monotone (cdf μ) ∧
      Tendsto (cdf μ) atBot (𝓝 0) ∧ Tendsto (cdf μ) atTop (𝓝 1) :=
  ⟨cdf_eq_real μ, monotone_cdf μ, tendsto_cdf_atBot μ, tendsto_cdf_atTop μ⟩

theorem distribution_determined_by_cdf (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (equal : ∀ x, μ.real (Iic x) = ν.real (Iic x)) : μ = ν := by
  apply Measure.eq_of_cdf
  ext x
  simpa only [cdf_eq_real] using equal x

theorem binomial_success_count_mass (n k : ℕ) (p : unitInterval) :
    (binomial n p).real {k} = (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) :=
  binomial_real_singleton n k p

theorem geometric_wait_mass (p : unitInterval) (positive : p ≠ 0) (k : ℕ) :
    (geometricMeasure p).real {k} = (1 - (p : ℝ)) ^ k * (p : ℝ) :=
  geometricMeasure_real_singleton positive k

theorem geometric_wait_normalization (p : unitInterval) (positive : p ≠ 0) :
    HasSum (fun k : ℕ => (1 - (p : ℝ)) ^ k * (p : ℝ)) 1 := hasSum_one_geometricMeasure positive

theorem geometric_survival_characterization (survival : ℕ → ℝ) (initial : survival 0 = 1) :
    (∀ m n, survival (m + n) = survival m * survival n) ↔
      ∀ n, survival n = survival 1 ^ n := by
  constructor
  · intro law n
    induction n with
    | zero => simpa only [pow_zero] using initial
    | succ n ih => rw [law n 1, ih, pow_succ]
  · intro power m n
    rw [power (m + n), power m, power n, pow_add]

theorem poisson_mass_and_normalization (r : ℝ≥0) :
    (∀ k : ℕ, (poissonMeasure r).real {k} = Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial) ∧
      HasSum (fun k : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial) 1 :=
  ⟨poissonMeasure_real_singleton r, hasSum_one_poissonMeasure r⟩

theorem binomial_point_mass_tends_to_poisson {p : ℕ → ℝ} {r : ℝ} (k : ℕ)
    (rate : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) * p n ^ k * (1 - p n) ^ (n - k)) atTop
      (𝓝 (Real.exp (-r) * r ^ k / k.factorial)) := tendsto_choose_mul_pow_of_tendsto_mul_atTop k rate

theorem exponential_distribution_survival {r t : ℝ} (rate : 0 < r) (nonnegative : 0 ≤ t) :
    (expMeasure r).real (Ioi t) = Real.exp (-(r * t)) := by
  let _ := isProbabilityMeasure_expMeasure rate
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real, cdf_expMeasure_eq rate,
    ite_eq_left nonnegative, sub_sub_cancel]

theorem exponential_distribution_memoryless {r s t : ℝ} (rate : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (expMeasure r).real (Ioi (s + t)) / (expMeasure r).real (Ioi s) = (expMeasure r).real (Ioi t) := by
  rw [exponential_distribution_survival rate (add_nonneg hs ht), exponential_distribution_survival rate hs,
    exponential_distribution_survival rate ht, mul_add, neg_add, Real.exp_add]
  field_simp [(Real.exp_pos (-(r * s))).ne']

theorem gaussian_density_normalization (μ : ℝ) {v : ℝ≥0} (positive : v ≠ 0) :
    ∫ x : ℝ, gaussianPDFReal μ v x = 1 := integral_gaussianPDFReal_eq_one μ positive

theorem gaussian_standardization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {μ : ℝ} {variance : ℝ≥0} (law : HasLaw X (gaussianReal μ variance) P) (positive : variance ≠ 0) :
    HasLaw (fun ω => (X ω - μ) / Real.sqrt variance) (gaussianReal 0 1) P := by
  have normalized := gaussianReal_div_const (gaussianReal_sub_const law μ) (Real.sqrt variance)
  have scale : NNReal.mk (Real.sqrt variance ^ 2) (sq_nonneg _) = variance :=
    Subtype.ext (Real.sq_sqrt variance.prop)
  simpa only [sub_self, zero_div, scale, div_self positive] using normalized

end MathTraverse.ProbabilityDistributions
