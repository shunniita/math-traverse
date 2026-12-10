module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.DenseEmbedding

@[expose] public section
namespace MathTraverse.FunctionalEquations

open Set

theorem additive_rational_values {f : ℝ → ℝ} (additive : ∀ x y, f (x + y) = f x + f y) (r : ℚ) :
    f (r : ℝ) = f 1 * (r : ℝ) := by
  have zero : f 0 = 0 := by linarith only [show f 0 = f 0 + f 0 by simpa only [add_zero] using additive 0 0]
  let F : ℝ →+ ℝ := { toFun := f, map_zero' := zero, map_add' := additive }
  have scalar := map_rat_smul F r (1 : ℝ)
  simp only [Rat.smul_def, mul_one] at scalar
  exact scalar.trans (mul_comm _ _)

theorem continuous_additive_linear {f : ℝ → ℝ} (continuous : Continuous f)
    (additive : ∀ x y, f (x + y) = f x + f y) : f = fun x => f 1 * x := by
  apply Rat.denseRange_cast.equalizer continuous (continuous_const.mul continuous_id)
  funext r
  exact additive_rational_values additive r

private theorem positive_of_multiplicative {f : ℝ → ℝ}
    (law : ∀ x y, f (x + y) = f x * f y) (nonzero : ∃ x, f x ≠ 0) : ∀ x, 0 < f x := by
  obtain ⟨w, witness⟩ := nonzero
  have atZero : f 0 = 1 := by
    apply mul_left_cancel₀ witness
    simpa only [add_zero, mul_one] using (law w 0).symm
  have allNonzero (x : ℝ) : f x ≠ 0 := by
    intro zero
    have opposite := law x (-x)
    rw [add_neg_cancel, atZero, zero, zero_mul] at opposite
    exact one_ne_zero opposite
  intro x
  have doubled : f x = f (x / 2) ^ 2 := by
    simpa only [show x / 2 + x / 2 = x by ring, pow_two] using law (x / 2) (x / 2)
  rw [doubled]
  exact sq_pos_of_ne_zero (allNonzero _)

theorem continuous_multiplicative_exponential {f : ℝ → ℝ} (continuous : Continuous f)
    (law : ∀ x y, f (x + y) = f x * f y) (nonzero : ∃ x, f x ≠ 0) :
    f = fun x => Real.exp (Real.log (f 1) * x) := by
  have positive := positive_of_multiplicative law nonzero
  have logContinuous : Continuous (fun x => Real.log (f x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (Real.continuousAt_log (positive x).ne').comp continuous.continuousAt
  have logLaw (x y : ℝ) : Real.log (f (x + y)) = Real.log (f x) + Real.log (f y) := by
    rw [law x y, Real.log_mul (positive x).ne' (positive y).ne']
  have linear := continuous_additive_linear logContinuous logLaw
  funext x
  rw [← congrFun linear x, Real.exp_log (positive x)]

theorem continuous_logarithmic {f : ℝ → ℝ} (continuous : ContinuousOn f (Ioi 0))
    (law : ∀ x y, 0 < x → 0 < y → f (x * y) = f x + f y) {x : ℝ} (positive : 0 < x) :
    f x = f (Real.exp 1) * Real.log x := by
  have composed : Continuous (fun t => f (Real.exp t)) :=
    continuousOn_univ.mp (continuous.comp Real.continuous_exp.continuousOn (fun t _ => Real.exp_pos t))
  have additive (u v : ℝ) : f (Real.exp (u + v)) = f (Real.exp u) + f (Real.exp v) := by
    rw [Real.exp_add]
    exact law _ _ (Real.exp_pos u) (Real.exp_pos v)
  simpa only [Real.exp_log positive] using congrFun (continuous_additive_linear composed additive) (Real.log x)

theorem continuous_positive_power {f : ℝ → ℝ} (continuous : ContinuousOn f (Ioi 0))
    (law : ∀ x y, 0 < x → 0 < y → f (x * y) = f x * f y)
    (nonzero : ∃ x, 0 < x ∧ f x ≠ 0) {x : ℝ} (positive : 0 < x) :
    f x = x ^ Real.log (f (Real.exp 1)) := by
  have composed : Continuous (fun t => f (Real.exp t)) :=
    continuousOn_univ.mp (continuous.comp Real.continuous_exp.continuousOn (fun t _ => Real.exp_pos t))
  have multiplicative (u v : ℝ) : f (Real.exp (u + v)) = f (Real.exp u) * f (Real.exp v) := by
    rw [Real.exp_add]
    exact law _ _ (Real.exp_pos u) (Real.exp_pos v)
  have composedNonzero : ∃ t, f (Real.exp t) ≠ 0 := by
    obtain ⟨w, wPositive, wNonzero⟩ := nonzero
    exact ⟨Real.log w, (Real.exp_log wPositive).symm ▸ wNonzero⟩
  have exponential := continuous_multiplicative_exponential composed multiplicative composedNonzero
  simpa only [Real.exp_log positive, Real.rpow_def_of_pos positive, mul_comm] using
    congrFun exponential (Real.log x)

theorem cosine_solves_dalembert (c x y : ℝ) :
    Real.cos (c * (x + y)) + Real.cos (c * (x - y)) = 2 * Real.cos (c * x) * Real.cos (c * y) := by
  rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
  ring

theorem hyperbolic_cosine_solves_dalembert (c x y : ℝ) :
    Real.cosh (c * (x + y)) + Real.cosh (c * (x - y)) = 2 * Real.cosh (c * x) * Real.cosh (c * y) := by
  rw [mul_add, mul_sub, Real.cosh_add, Real.cosh_sub]
  ring

theorem dalembert_zero :
    let f : ℝ → ℝ := fun _ => 0
    ∀ x y, f (x + y) + f (x - y) = 2 * f x * f y := by simp

theorem dalembert_nonzero_even {f : ℝ → ℝ}
    (law : ∀ x y, f (x + y) + f (x - y) = 2 * f x * f y) (nonzero : ∃ x, f x ≠ 0) :
    f 0 = 1 ∧ ∀ x, f (-x) = f x := by
  obtain ⟨x, witness⟩ := nonzero
  have atZero : f 0 = 1 := by
    have equation := law x 0
    simp only [add_zero, sub_zero] at equation
    apply mul_left_cancel₀ witness
    linarith only [equation]
  refine ⟨atZero, fun t => ?_⟩
  have equation := law 0 t
  simp only [zero_add, zero_sub, atZero, mul_one] at equation
  linarith only [equation]

end MathTraverse.FunctionalEquations
