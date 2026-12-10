module

public import DifferentiationRules

@[expose] public section
namespace MathTraverse.DifferentialEquations

open MathTraverse.Derivatives MathTraverse.TrigDerivatives

theorem integrating_factor_derivative {y P : ℝ → ℝ} {x dy p : ℝ}
    (solutionDerivative : HasDerivAt y dy x) (primitiveDerivative : HasDerivAt P p x) :
    HasDerivAt (fun t => Real.exp (P t) * y t) (Real.exp (P x) * (dy + p * y x)) x := by
  have multiplier : HasDerivAt (fun t => Real.exp (P t)) (Real.exp (P x) * p) x :=
    (Real.hasDerivAt_exp (P x)).comp x primitiveDerivative
  apply (product_rule multiplier solutionDerivative).congr_deriv
  ring

theorem first_order_linear_general_solution {y P H p q dy : ℝ → ℝ}
    (solutionDerivative : ∀ x, HasDerivAt y (dy x) x) (primitiveDerivative : ∀ x, HasDerivAt P (p x) x)
    (rightPrimitive : ∀ x, HasDerivAt H (Real.exp (P x) * q x) x)
    (equation : ∀ x, dy x + p x * y x = q x) :
    ∃ C : ℝ, ∀ x, y x = Real.exp (-P x) * (H x + C) := by
  let difference (x : ℝ) := Real.exp (P x) * y x - H x
  have derivative (x : ℝ) : HasDerivAt difference 0 x := by
    have factor := integrating_factor_derivative (solutionDerivative x) (primitiveDerivative x)
    rw [equation x] at factor
    have subtracted := factor.sub (rightPrimitive x)
    rw [sub_self] at subtracted
    exact subtracted
  refine ⟨difference 0, fun x => ?_⟩
  have constant := constant_of_derivative_zero derivative x 0
  have product : Real.exp (P x) * y x = H x + difference 0 := by
    exact (sub_eq_iff_eq_add'.mp constant)
  rw [← product, Real.exp_neg, ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

theorem proportional_growth {y P p : ℝ → ℝ} (primitiveDerivative : ∀ x, HasDerivAt P (p x) x)
    (equation : ∀ x, HasDerivAt y (p x * y x) x) (x : ℝ) :
    y x = y 0 * Real.exp (P x - P 0) := by
  let scaled (t : ℝ) := Real.exp (-P t) * y t
  have derivative (t : ℝ) : HasDerivAt scaled 0 t := by
    have primitive : HasDerivAt (fun s => -P s) (-(p t)) t := (primitiveDerivative t).neg
    have factor := integrating_factor_derivative (equation t) primitive
    rw [neg_mul, add_neg_cancel, mul_zero] at factor
    exact factor
  have equality := constant_of_derivative_zero derivative x 0
  change Real.exp (-P x) * y x = Real.exp (-P 0) * y 0 at equality
  calc
    y x = Real.exp (P x) * (Real.exp (-P x) * y x) := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = y 0 * Real.exp (P x - P 0) := by rw [equality, ← mul_assoc, ← Real.exp_add, sub_eq_add_neg, mul_comm]

theorem simple_growth_solution {y : ℝ → ℝ} (equation : ∀ x, HasDerivAt y (x * y x) x) (x : ℝ) :
    y x = y 0 * Real.exp (x ^ 2 / 2) := by
  have primitive (t : ℝ) : HasDerivAt (fun z : ℝ => z ^ 2 / 2) t t := by
    convert (derivative_of_natural_power 2 t).div_const 2 using 1
    norm_num
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero] using proportional_growth primitive equation x

theorem harmonic_energy_constant {y v : ℝ → ℝ} (ω : ℝ) (velocity : ∀ x, HasDerivAt y (v x) x)
    (acceleration : ∀ x, HasDerivAt v (-(ω ^ 2) * y x) x) (x : ℝ) :
    v x ^ 2 + ω ^ 2 * y x ^ 2 = v 0 ^ 2 + ω ^ 2 * y 0 ^ 2 := by
  have derivative (t : ℝ) : HasDerivAt (fun s => v s ^ 2 + ω ^ 2 * y s ^ 2) 0 t := by
    convert ((acceleration t).pow 2).add (((velocity t).pow 2).const_mul (ω ^ 2)) using 1
    norm_num
    ring
  exact constant_of_derivative_zero derivative x 0

theorem harmonic_motion_solution {y v : ℝ → ℝ} {ω : ℝ} (nonzero : ω ≠ 0)
    (velocity : ∀ x, HasDerivAt y (v x) x) (acceleration : ∀ x, HasDerivAt v (-(ω ^ 2) * y x) x)
    (x : ℝ) : y x = y 0 * Real.cos (ω * x) + (v 0 / ω) * Real.sin (ω * x) := by
  let reference (t : ℝ) := y 0 * Real.cos (ω * t) + (v 0 / ω) * Real.sin (ω * t)
  let referenceVelocity (t : ℝ) := -(ω * y 0) * Real.sin (ω * t) + v 0 * Real.cos (ω * t)
  have phaseDeriv (t : ℝ) : HasDerivAt (fun x => ω * x) ω t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul ω
  have velocityDeriv (t : ℝ) : HasDerivAt reference (referenceVelocity t) t := by
    have dcos := (cosine_hasDerivAt (ω * t)).comp t (phaseDeriv t)
    have dsin := (sine_hasDerivAt (ω * t)).comp t (phaseDeriv t)
    apply ((dcos.const_mul (y 0)).add (dsin.const_mul (v 0 / ω))).congr_deriv
    simp only [referenceVelocity]
    field_simp [nonzero]
  have accelerationDeriv (t : ℝ) : HasDerivAt referenceVelocity (-(ω ^ 2) * reference t) t := by
    have dcos := (cosine_hasDerivAt (ω * t)).comp t (phaseDeriv t)
    have dsin := (sine_hasDerivAt (ω * t)).comp t (phaseDeriv t)
    apply ((dsin.const_mul (-(ω * y 0))).add (dcos.const_mul (v 0))).congr_deriv
    simp only [reference]
    field_simp [nonzero]
    ring
  have atZero : y 0 - reference 0 = 0 := by simp [reference]
  have velocityZero : v 0 - referenceVelocity 0 = 0 := by simp [referenceVelocity]
  have energy := harmonic_energy_constant (y := fun t => y t - reference t)
    (v := fun t => v t - referenceVelocity t) ω
    (fun t => (velocity t).sub (velocityDeriv t))
    (fun t => by
      rw [mul_sub]
      exact (acceleration t).sub (accelerationDeriv t)) x
  rw [atZero, velocityZero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at energy
  have weightedSquare : ω ^ 2 * (y x - reference x) ^ 2 ≤ 0 :=
    (le_add_of_nonneg_left (sq_nonneg (v x - referenceVelocity x))).trans_eq energy
  have differenceZero : (y x - reference x) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right weightedSquare (sq_pos_of_ne_zero nonzero)
  have equal : y x - reference x = 0 := sq_eq_zero_iff.mp (le_antisymm differenceZero (sq_nonneg _))
  exact sub_eq_zero.mp equal

end MathTraverse.DifferentialEquations
