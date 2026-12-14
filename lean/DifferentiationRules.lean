module

public import Derivatives
public import TrigDerivatives
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section
namespace MathTraverse.Derivatives

open Filter Set
open scoped Topology

theorem product_rule {f g : ℝ → ℝ} {x df dg : ℝ} (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun t => f t * g t) (df * g x + f x * dg) x := hf.mul hg

theorem quotient_rule {f g : ℝ → ℝ} {x df dg : ℝ} (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x)
    (nonzero : g x ≠ 0) : HasDerivAt (fun t => f t / g t) ((df * g x - f x * dg) / (g x) ^ 2) x :=
  hf.div hg nonzero

theorem chain_rule {f g : ℝ → ℝ} {x df dg : ℝ} (hf : HasDerivAt f df (g x)) (hg : HasDerivAt g dg x) :
    HasDerivAt (f ∘ g) (df * dg) x := hf.comp x hg

theorem locally_inverse_derivative {f g : ℝ → ℝ} {b df : ℝ} (inverseContinuous : ContinuousAt g b)
    (derivative : HasDerivAt f df (g b)) (nonzero : df ≠ 0) (inverse : ∀ᶠ y in 𝓝 b, f (g y) = y) :
    HasDerivAt g (1 / df) b := by
  simpa only [one_div] using HasDerivAt.of_local_left_inverse inverseContinuous derivative nonzero inverse

theorem integer_power_derivative (n : ℤ) (x : ℝ) (defined : x ≠ 0 ∨ 0 ≤ n) :
    HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * x ^ (n - 1)) x := hasDerivAt_zpow n x defined

theorem arcsine_derivative {x : ℝ} (inside : x ∈ Ioo (-1) 1) :
    HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x := Real.hasDerivAt_arcsin inside.1.ne' inside.2.ne

theorem arctangent_derivative (x : ℝ) : HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x :=
  Real.hasDerivAt_arctan x

theorem base_power_derivative {a : ℝ} (positive : 0 < a) (x : ℝ) :
    HasDerivAt (fun t : ℝ => a ^ t) (Real.log a * a ^ x) x := by
  have inner : HasDerivAt (fun t : ℝ => Real.log a * t) (Real.log a) x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (Real.log a)
  simpa only [Function.comp_def, Real.rpow_def_of_pos positive, mul_comm] using
    (Real.hasDerivAt_exp (Real.log a * x)).comp x inner

theorem base_power_secant_monotone {a : ℝ} (positive : 0 < a) :
    MonotoneOn (fun h : ℝ => (a ^ h - 1) / h) (Ioi 0) := by
  intro x hx y hy ordered
  simpa only [Real.rpow_zero, sub_zero] using
    (convexOn_rpow_left positive).secant_mono (a := 0) (mem_univ _) (mem_univ _) (mem_univ _)
      (show x ≠ 0 from hx.ne') (show y ≠ 0 from hy.ne') ordered

theorem base_power_secant_limit {a : ℝ} (positive : 0 < a) :
    Tendsto (fun h : ℝ => (a ^ h - 1) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.log a)) := by
  have derivative := (base_power_derivative positive 0).tendsto_slope
  simpa only [slope_fun_def_field, Real.rpow_zero, sub_zero, mul_one] using derivative

theorem base_power_rate_positive {a : ℝ} (increasing : 1 < a) : 0 < Real.log a := Real.log_pos increasing

theorem base_power_rate_scale {a : ℝ} (positive : 0 < a) (c : ℝ) : Real.log (a ^ c) = c * Real.log a :=
  Real.log_rpow positive c

theorem normalized_exponential_base :
    ∃! a : ℝ, 0 < a ∧ Real.log a = 1 := by
  refine ⟨Real.exp 1, ⟨Real.exp_pos _, Real.log_exp _⟩, ?_⟩
  rintro a ⟨positive, rate⟩
  exact (Real.exp_log positive).symm.trans (congrArg Real.exp rate)

theorem logarithm_derivative {x : ℝ} (positive : 0 < x) :
    HasDerivAt Real.log (1 / x) x := by simpa only [one_div] using Real.hasDerivAt_log positive.ne'

theorem logarithm_base_derivative {a x : ℝ} (aPositive : 0 < a) (aNotOne : a ≠ 1) (xPositive : 0 < x) :
    HasDerivAt (fun t => Real.log t / Real.log a) (1 / (x * Real.log a)) x := by
  have rate : Real.log a ≠ 0 := fun h => aNotOne (by simpa only [h, Real.exp_zero] using (Real.exp_log aPositive).symm)
  have derivative := (logarithm_derivative xPositive).div_const (Real.log a)
  convert derivative using 1
  field_simp [xPositive.ne', rate]

theorem real_power_derivative {x : ℝ} (positive : 0 < x) (α : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ α) (α * x ^ (α - 1)) x :=
  Real.hasDerivAt_rpow_const (Or.inl positive.ne')

theorem iterated_derivative_power (n k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ => t ^ n) x = (n.descFactorial k : ℝ) * x ^ (n - k) :=
  iteratedDeriv_pow n k

theorem iterated_derivative_exponential (n : ℕ) : iteratedDeriv n Real.exp = Real.exp := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (Real.hasDerivAt_exp x).deriv

theorem iterated_derivative_sine (n : ℕ) :
    iteratedDeriv n Real.sin = fun x => Real.sin (x + n * Real.pi / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have derivative := (TrigDerivatives.sine_hasDerivAt (x + (n : ℝ) * Real.pi / 2)).comp x
      ((hasDerivAt_id x).add_const ((n : ℝ) * Real.pi / 2))
    have phase : x + ((n + 1 : ℕ) : ℝ) * Real.pi / 2 = (x + n * Real.pi / 2) + Real.pi / 2 := by
      push_cast
      ring
    simpa only [Function.comp_def, id_eq, mul_one, phase, Real.sin_add_pi_div_two] using derivative.deriv

end MathTraverse.Derivatives
