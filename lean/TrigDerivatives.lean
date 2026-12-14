module

public import ArcComparison
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

namespace MathTraverse.TrigDerivatives

open Filter ArcComparison
open scoped Topology

theorem sine_div_limit_from_arc : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  apply GeometricSine.sine_div_limit.congr'
  have near : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), x ∈ Metric.ball 0 (Real.pi / 2) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [near] with x hx
  have bound : |x| < Real.pi / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  rw [geometricSine_eq_sin bound.le]

theorem cos_difference_bound {x : ℝ} (nonzero : x ≠ 0) :
    |(Real.cos x - 1) / x| ≤ |x| / 2 := by
  have half := Real.cos_two_mul_eq_one_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at half
  have sine := sq_le_sq.mpr (Real.abs_sin_le_abs (x := x / 2))
  have bound : 1 - Real.cos x ≤ x ^ 2 / 2 := by nlinarith
  rw [abs_div, abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one x)), neg_sub]
  apply (div_le_iff₀ (abs_pos.mpr nonzero)).mpr
  rw [div_mul_eq_mul_div, ← pow_two, sq_abs]
  exact bound

theorem cos_difference_div_limit : Tendsto (fun x : ℝ => (Real.cos x - 1) / x) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε ε₀
  refine ⟨2 * ε, by positivity, fun x hx near => ?_⟩
  have h : |x| < 2 * ε := by simpa [Real.dist_eq] using near
  rw [Real.dist_eq, sub_zero]
  exact (cos_difference_bound (show x ≠ 0 from hx)).trans_lt (by linarith)

theorem sine_hasDerivAt (x : ℝ) : HasDerivAt Real.sin (Real.cos x) x := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have limit : Tendsto (fun h : ℝ => Real.sin x * ((Real.cos h - 1) / h) + Real.cos x * (Real.sin h / h))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Real.cos x)) := by
    simpa only [mul_zero, mul_one, zero_add] using
      (cos_difference_div_limit.const_mul (Real.sin x)).add (sine_div_limit_from_arc.const_mul (Real.cos x))
  apply limit.congr'
  exact Eventually.of_forall fun h => by
    simp only [smul_eq_mul, Real.sin_add, div_eq_mul_inv]
    ring

theorem cosine_hasDerivAt (x : ℝ) : HasDerivAt Real.cos (-Real.sin x) x := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have limit : Tendsto (fun h : ℝ => Real.cos x * ((Real.cos h - 1) / h) - Real.sin x * (Real.sin h / h))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-Real.sin x)) := by
    simpa only [mul_zero, mul_one, zero_sub] using
      (cos_difference_div_limit.const_mul (Real.cos x)).sub (sine_div_limit_from_arc.const_mul (Real.sin x))
  apply limit.congr'
  exact Eventually.of_forall fun h => by
    simp only [smul_eq_mul, Real.cos_add, div_eq_mul_inv]
    ring

theorem tangent_hasDerivAt {x : ℝ} (nonzero : Real.cos x ≠ 0) : HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := by
  have h := (sine_hasDerivAt x).div (cosine_hasDerivAt x) nonzero
  rw [show Real.cos x * Real.cos x - Real.sin x * -Real.sin x = 1 by
    nlinarith [Real.sin_sq_add_cos_sq x]] at h
  rwa [show Real.tan = Real.sin / Real.cos from funext Real.tan_eq_sin_div_cos]

theorem sine_in_degrees_hasDerivAt_zero :
    HasDerivAt (fun x : ℝ => Real.sin (Real.pi / 180 * x)) (Real.pi / 180) 0 := by
  have inner : HasDerivAt (fun x : ℝ => Real.pi / 180 * x) (Real.pi / 180) 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (Real.pi / 180)
  have outer : HasDerivAt Real.sin 1 (Real.pi / 180 * 0) := by
    simpa only [mul_zero, Real.cos_zero] using sine_hasDerivAt 0
  have composition := outer.comp 0 inner
  rw [one_mul] at composition
  exact composition

end MathTraverse.TrigDerivatives
