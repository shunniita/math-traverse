module

public import TrigDerivatives
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace MathTraverse.IntegrationTechniques

open Filter MeasureTheory Real Set
open scoped BigOperators Interval Topology

theorem integral_reflect_interval (f : ℝ → ℝ) (a : ℝ) :
    (∫ x in (0 : ℝ)..a, f x) = ∫ x in (0 : ℝ)..a, f (a - x) := by
  symm
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

theorem integral_symmetry_odd {f : ℝ → ℝ} (odd : Function.Odd f) (continuous : Continuous f) (a : ℝ) :
    (∫ x in -a..a, f x) = 0 := by
  have left : (∫ x in -a..0, f x) = -(∫ x in (0 : ℝ)..a, f x) := by
    rw [← intervalIntegral.integral_neg]
    simp_rw [show ∀ x, -f x = f (-x) from fun x => (odd x).symm]
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (continuous.intervalIntegrable (-a) 0)
    (continuous.intervalIntegrable 0 a), left, neg_add_cancel]

theorem integral_symmetry_even {f : ℝ → ℝ} (even : Function.Even f) (continuous : Continuous f) (a : ℝ) :
    (∫ x in -a..a, f x) = 2 * ∫ x in (0 : ℝ)..a, f x := by
  have left : (∫ x in -a..0, f x) = ∫ x in (0 : ℝ)..a, f x := by
    have reflection := intervalIntegral.integral_comp_neg (a := 0) (b := a) f
    simpa only [show ∀ x, f (-x) = f x from even, neg_zero] using reflection.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (continuous.intervalIntegrable (-a) 0)
    (continuous.intervalIntegrable 0 a), left, two_mul]

theorem wallis_integral_recurrence (n : ℕ) :
    (∫ x in (0 : ℝ)..(π / 2), sin x ^ (n + 2)) =
      ((n : ℝ) + 1) / (n + 2) * ∫ x in (0 : ℝ)..(π / 2), sin x ^ n := by
  rw [integral_sin_pow]
  simp

theorem wallis_product_limit :
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, ((2 : ℝ) * k + 2) / (2 * k + 1) * ((2 * k + 2) / (2 * k + 3)))
      atTop (𝓝 (π / 2)) := Real.tendsto_prod_pi_div_two

theorem tangent_half_angle_substitution (x : ℝ) (nonzero : cos (x / 2) ≠ 0) :
    let t := tan (x / 2)
    sin x = 2 * t / (1 + t ^ 2) ∧ cos x = (1 - t ^ 2) / (1 + t ^ 2) := by
  let y := x / 2
  change sin x = 2 * tan y / (1 + tan y ^ 2) ∧ cos x = (1 - tan y ^ 2) / (1 + tan y ^ 2)
  have cosNe : cos y ≠ 0 := nonzero
  have identity : 1 + tan y ^ 2 = 1 / cos y ^ 2 := by
    rw [tan_eq_sin_div_cos, div_pow]
    calc
      _ = cos y ^ 2 / cos y ^ 2 + sin y ^ 2 / cos y ^ 2 := by rw [div_self (pow_ne_zero _ cosNe)]
      _ = _ := by rw [← add_div, add_comm, sin_sq_add_cos_sq]
  have double : x = 2 * y := by unfold y; ring
  constructor
  · rw [double, sin_two_mul, identity, tan_eq_sin_div_cos]
    field_simp [nonzero]
  · rw [double, cos_two_mul', identity, tan_eq_sin_div_cos]
    field_simp [cosNe]

theorem reciprocal_power_integrable_iff (p : ℝ) :
    IntegrableOn (fun x : ℝ => x ^ (-p)) (Ioi 1) ↔ 1 < p := by
  rw [integrableOn_Ioi_rpow_iff zero_lt_one, neg_lt_neg_iff]

theorem reciprocal_power_integral {p : ℝ} (convergent : 1 < p) :
    (∫ x in Ioi (1 : ℝ), x ^ (-p)) = 1 / (p - 1) := by
  rw [integral_Ioi_rpow_of_lt (by linarith : -p < -1) zero_lt_one]
  rw [one_rpow, show -p + 1 = -(p - 1) by ring, neg_div_neg_eq]

end MathTraverse.IntegrationTechniques
