module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
namespace MathTraverse.MultivariableCalculus

open Filter MeasureTheory Set
open scoped Topology

noncomputable def axisCounterexample (p : ℝ × ℝ) : ℝ := p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

theorem axis_counterexample_has_partial_derivatives :
    HasDerivAt (fun x => axisCounterexample (x, 0)) 0 0 ∧
      HasDerivAt (fun y => axisCounterexample (0, y)) 0 0 := by
  constructor <;> simpa only [axisCounterexample, mul_zero, zero_mul, zero_div] using
    (hasDerivAt_const (0 : ℝ) (0 : ℝ))

theorem axis_counterexample_not_continuous : ¬ ContinuousAt axisCounterexample (0, 0) := by
  intro continuous
  have diagonal : ContinuousAt (fun t : ℝ => (t, t)) 0 := continuousAt_id.prodMk continuousAt_id
  have combined : ContinuousAt (fun t : ℝ => axisCounterexample (t, t)) 0 :=
    ContinuousAt.comp (f := fun t : ℝ => (t, t)) continuous diagonal
  have limit : Tendsto (fun t : ℝ => axisCounterexample (t, t)) (𝓝[≠] 0) (𝓝 (axisCounterexample (0, 0))) :=
    combined.tendsto.mono_left nhdsWithin_le_nhds
  have equal : (fun t : ℝ => axisCounterexample (t, t)) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => (1 / 2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have nonzero : t ≠ 0 := ht
    unfold axisCounterexample
    dsimp
    field_simp [show t ^ 2 + t ^ 2 ≠ 0 by positivity]
    ring
  have atOrigin : axisCounterexample (0, 0) = 0 := by simp [axisCounterexample]
  rw [atOrigin] at limit
  have contradiction := tendsto_nhds_unique (limit.congr' equal) tendsto_const_nhds
  norm_num at contradiction

theorem mixed_directions_commute {f : ℝ × ℝ → ℝ} {df : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)}
    {p : ℝ × ℝ} {ddf : ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ)}
    (first : ∀ q, HasFDerivAt f (df q) q) (second : HasFDerivAt df ddf p) :
    ddf (1, 0) (0, 1) = ddf (0, 1) (1, 0) :=
  second_derivative_symmetric first second (1, 0) (0, 1)

theorem fubini_rectangle {f : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (continuous : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    (∫ p in Icc a b ×ˢ Icc c d, f p) = (∫ x in Icc a b, ∫ y in Icc c d, f (x, y)) ∧
      (∫ p in Icc a b ×ˢ Icc c d, f p) = (∫ y in Icc c d, ∫ x in Icc a b, f (x, y)) := by
  have integrable : Integrable f (((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact continuous.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  constructor
  · rw [← show ((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Icc c d)) =
        volume.restrict (Icc a b ×ˢ Icc c d) from Measure.prod_restrict _ _]
    exact integral_prod f integrable
  · rw [← show ((volume : Measure ℝ).restrict (Icc a b)).prod (volume.restrict (Icc c d)) =
        volume.restrict (Icc a b ×ˢ Icc c d) from Measure.prod_restrict _ _]
    exact integral_prod_symm f integrable

theorem gaussian_integrable : Integrable (fun x : ℝ => Real.exp (-(x ^ 2))) := by
  simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (b := 1) one_pos

theorem gaussian_integral : (∫ x : ℝ, Real.exp (-(x ^ 2))) = Real.sqrt Real.pi := by
  simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)

theorem gaussian_integral_half_exponent :
    (∫ x : ℝ, Real.exp (-(x ^ 2) / 2)) = Real.sqrt (2 * Real.pi) := by
  have exponent (x : ℝ) : -(x ^ 2) / 2 = -(1 / 2) * x ^ 2 := by ring
  have factor : Real.pi / (1 / 2) = 2 * Real.pi := by ring
  simpa only [exponent, factor] using integral_gaussian (1 / 2)

theorem planar_change_of_variables {f : ℝ × ℝ → ℝ × ℝ} {D : Set (ℝ × ℝ)}
    {df : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)} (measurable : MeasurableSet D)
    (derivative : ∀ x ∈ D, HasFDerivWithinAt f (df x) D x) (injective : InjOn f D) (g : ℝ × ℝ → ℝ) :
    (∫ p in f '' D, g p) = ∫ p in D, |(df p).det| * g (f p) := by
  simpa only [smul_eq_mul] using integral_image_eq_integral_abs_det_fderiv_smul volume measurable derivative injective g

theorem polar_jacobian (r θ : ℝ) : (fderivPolarCoordSymm (r, θ)).det = r :=
  det_fderivPolarCoordSymm (r, θ)

theorem polar_integration (f : ℝ × ℝ → ℝ) :
    (∫ p : ℝ × ℝ, f p) =
      ∫ q in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, q.1 * f (q.1 * Real.cos q.2, q.1 * Real.sin q.2) := by
  have target : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  simpa only [target, polarCoord_symm_apply, smul_eq_mul] using (integral_comp_polarCoord_symm f).symm

end MathTraverse.MultivariableCalculus
