module

public import Derivatives
public import FunctionalEquations
public import TrigDerivatives
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace MathTraverse.Dalembert

open FunctionalEquations
open scoped Interval

private theorem shifted_difference_derivative {f d : ℝ → ℝ} (derivative : ∀ x, HasDerivAt f (d x) x)
    (a c x : ℝ) : HasDerivAt (fun t => (f (t + a) - f (t - a)) / c)
      ((d (x + a) - d (x - a)) / c) x := by
  have left := (derivative (x + a)).comp x ((hasDerivAt_id x).add_const a)
  have right := (derivative (x - a)).comp x ((hasDerivAt_id x).sub_const a)
  simpa [Function.comp_def] using (left.sub right).div_const c

private theorem shifted_sum_derivative {f d : ℝ → ℝ} (derivative : ∀ x, HasDerivAt f (d x) x)
    (a x : ℝ) : HasDerivAt (fun t => f (t + a) + f (t - a)) (d (x + a) + d (x - a)) x := by
  have left := (derivative (x + a)).comp x ((hasDerivAt_id x).add_const a)
  have right := (derivative (x - a)).comp x ((hasDerivAt_id x).sub_const a)
  change HasDerivAt ((fun t => f (t + a)) + (fun t => f (t - a))) _ _
  simpa [Function.comp_def] using left.add right

private theorem law_for_derivative {f d : ℝ → ℝ} (derivative : ∀ x, HasDerivAt f (d x) x)
    {g : ℝ → ℝ} (law : ∀ x y, f (x + y) + f (x - y) = 2 * f x * g y) :
    ∀ x y, d (x + y) + d (x - y) = 2 * d x * g y := by
  intro x y
  have functions : (fun t => f (t + y) + f (t - y)) = fun t => 2 * g y * f t := by
    funext t
    rw [law]
    ring
  have left := shifted_sum_derivative derivative y x
  rw [functions] at left
  have values := left.unique ((derivative x).const_mul (2 * g y))
  convert values using 1
  ring

private theorem nonzero_solution_second_derivative {f : ℝ → ℝ} (continuous : Continuous f)
    (law : ∀ x y, f (x + y) + f (x - y) = 2 * f x * f y) (nonzero : ∃ x, f x ≠ 0) :
    ∃ (d : ℝ → ℝ) (k : ℝ), d 0 = 0 ∧ (∀ x, HasDerivAt f (d x) x) ∧ ∀ x, HasDerivAt d (k * f x) x := by
  obtain ⟨atZero, even⟩ := dalembert_nonzero_even law nonzero
  let F (x : ℝ) := ∫ t in (0 : ℝ)..x, f t
  have integralDerivative (x : ℝ) : HasDerivAt F (f x) x := (continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  obtain ⟨a, ha⟩ : ∃ a, F a ≠ 0 := by
    by_contra! zero
    have const : F = fun _ => 0 := funext zero
    have atOrigin := integralDerivative 0
    rw [const] at atOrigin
    exact one_ne_zero (atZero.symm.trans (atOrigin.unique (hasDerivAt_const 0 (0 : ℝ))))
  have identity (x : ℝ) : F (x + a) - F (x - a) = 2 * f x * F a := by
    have leftContinuous : Continuous (fun t => f (x + t)) := continuous.comp (continuous_const.add continuous_id)
    have rightContinuous : Continuous (fun t => f (x - t)) := continuous.comp (continuous_const.sub continuous_id)
    calc
      _ = ∫ t in x - a..x + a, f t :=
        intervalIntegral.integral_interval_sub_left (continuous.intervalIntegrable _ _) (continuous.intervalIntegrable _ _)
      _ = (∫ t in x - a..x, f t) + ∫ t in x..x + a, f t :=
        (intervalIntegral.integral_add_adjacent_intervals (continuous.intervalIntegrable _ _)
          (continuous.intervalIntegrable _ _)).symm
      _ = ∫ t in (0 : ℝ)..a, f (x + t) + f (x - t) := by
        rw [intervalIntegral.integral_add (leftContinuous.intervalIntegrable 0 a) (rightContinuous.intervalIntegrable 0 a),
          intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_sub_left, add_zero, sub_zero, add_comm]
      _ = _ := by simp only [law, intervalIntegral.integral_const_mul, F]
  let c := 2 * F a
  have cNonzero : c ≠ 0 := mul_ne_zero (by norm_num) ha
  have formula : f = fun x => (F (x + a) - F (x - a)) / c := by
    funext x
    apply (eq_div_iff cNonzero).mpr
    rw [identity]
    dsimp [c]
    ring
  let d (x : ℝ) := (f (x + a) - f (x - a)) / c
  let e (x : ℝ) := (d (x + a) - d (x - a)) / c
  have hf (x : ℝ) : HasDerivAt f (d x) x := by
    rw [formula]
    exact shifted_difference_derivative integralDerivative a c x
  have hd (x : ℝ) : HasDerivAt d (e x) x := shifted_difference_derivative hf a c x
  have secondLaw := law_for_derivative hd (law_for_derivative hf law)
  have oddD (t : ℝ) : d (-t) = -d t := by
    dsimp [d]
    rw [show -t + a = -(t - a) by ring, show -t - a = -(t + a) by ring, even, even]
    ring
  have second (x : ℝ) : e x = e 0 * f x := by
    have specialization := secondLaw 0 x
    have eEven : e (-x) = e x := by
      dsimp [e]
      rw [show -x + a = -(x - a) by ring, show -x - a = -(x + a) by ring, oddD, oddD]
      ring
    simp only [zero_add, zero_sub, eEven] at specialization
    linarith only [specialization]
  have firstZero : d 0 = 0 := by simp [d, even]
  exact ⟨d, e 0, firstZero, hf, fun x => second x ▸ hd x⟩

private theorem zero_solution_of_second_derivative {f d : ℝ → ℝ} (k : ℝ) (initial : f 0 = 0) (initialD : d 0 = 0)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x, HasDerivAt d (k * f x) x) : ∀ x, f x = 0 := by
  by_cases negative : k < 0
  · let energy (x : ℝ) := d x ^ 2 - k * f x ^ 2
    have energyDerivative (x : ℝ) : HasDerivAt energy 0 x := by
      convert ((hd x).pow 2).sub (((hf x).pow 2).const_mul k) using 1
      ring
    intro x
    have zero : energy x = 0 := (Derivatives.constant_of_derivative_zero energyDerivative x 0).trans (by simp [energy, initial, initialD])
    by_contra nonzero
    dsimp [energy] at zero
    linarith [sq_nonneg (d x), mul_neg_of_neg_of_pos negative (sq_pos_of_ne_zero nonzero)]
  · let c := Real.sqrt k
    have square : c ^ 2 = k := Real.sq_sqrt (le_of_not_gt negative)
    let g (x : ℝ) := d x - c * f x
    have hg (x : ℝ) : HasDerivAt g (-c * g x) x := by
      convert (hd x).sub ((hf x).const_mul c) using 1
      dsimp [g]
      rw [← square]
      ring
    have vanish (u : ℝ → ℝ) (b : ℝ) (uZero : u 0 = 0) (hu : ∀ x, HasDerivAt u (-b * u x) x) : ∀ x, u x = 0 := by
      intro x
      let v (t : ℝ) := u t * Real.exp (b * t)
      have dv (t : ℝ) : HasDerivAt v 0 t := by
        have linear := (hasDerivAt_id t).const_mul b
        have de : HasDerivAt (fun s => Real.exp (b * s)) (Real.exp (b * t) * b) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (b * t)).comp t linear
        convert (hu t).mul de using 1
        ring
      have zero : v x = 0 := (Derivatives.constant_of_derivative_zero dv x 0).trans (by simp [v, uZero])
      exact (mul_eq_zero.mp zero).resolve_right (Real.exp_ne_zero _)
    have gZero := vanish g c (by simp [g, initial, initialD]) hg
    apply vanish f (-c) initial
    intro x
    have derivative : d x = c * f x := sub_eq_zero.mp (gZero x)
    rw [neg_neg, ← derivative]
    exact hf x

theorem continuous_solution_classification {f : ℝ → ℝ} (continuous : Continuous f)
    (law : ∀ x y, f (x + y) + f (x - y) = 2 * f x * f y) :
    f = (fun _ => 0) ∨ (∃ c : ℝ, f = fun x => Real.cos (c * x)) ∨ (∃ c : ℝ, f = fun x => Real.cosh (c * x)) := by
  by_cases! nonzero : ∃ x, f x ≠ 0
  · obtain ⟨atZero, _⟩ := dalembert_nonzero_even law nonzero
    obtain ⟨d, k, dZero, hf, hd⟩ := nonzero_solution_second_derivative continuous law nonzero
    have compare {g v : ℝ → ℝ} (gZero : g 0 = 1) (vZero : v 0 = 0)
        (hg : ∀ x, HasDerivAt g (v x) x) (hv : ∀ x, HasDerivAt v (k * g x) x) : f = g := by
      have initial : (fun x => f x - g x) 0 = 0 := by simp [atZero, gZero]
      have initialD : (fun x => d x - v x) 0 = 0 := by simp [dZero, vZero]
      have zero := zero_solution_of_second_derivative k initial initialD (fun x => (hf x).sub (hg x)) (fun x => by
        change HasDerivAt (fun t => d t - v t) (k * (f x - g x)) x
        rw [mul_sub]
        exact (hd x).sub (hv x))
      exact funext (fun x => sub_eq_zero.mp (zero x))
    by_cases negative : k < 0
    · let c := Real.sqrt (-k)
      have square : c ^ 2 = -k := Real.sq_sqrt (neg_nonneg.mpr negative.le)
      refine Or.inr (Or.inl ⟨c, compare (v := fun x => -c * Real.sin (c * x)) (by simp) (by simp) ?_ ?_⟩)
      · intro x
        have linear := (hasDerivAt_id x).const_mul c
        convert (TrigDerivatives.cosine_hasDerivAt (c * x)).comp x linear using 1 <;> simp [Function.comp_def]
        ring
      · intro x
        have linear := (hasDerivAt_id x).const_mul c
        have derivative := ((TrigDerivatives.sine_hasDerivAt (c * x)).comp x linear).const_mul (-c)
        have eq : k = -(c ^ 2) := by rw [square, neg_neg]
        convert derivative using 1 <;> simp [eq]
        ring
    · let c := Real.sqrt k
      have square : c ^ 2 = k := Real.sq_sqrt (le_of_not_gt negative)
      refine Or.inr (Or.inr ⟨c, compare (v := fun x => c * Real.sinh (c * x)) (by simp) (by simp) ?_ ?_⟩)
      · intro x
        have linear := (hasDerivAt_id x).const_mul c
        convert (Real.hasDerivAt_cosh (c * x)).comp x linear using 1 <;> simp [Function.comp_def]
        ring
      · intro x
        have linear := (hasDerivAt_id x).const_mul c
        convert ((Real.hasDerivAt_sinh (c * x)).comp x linear).const_mul c using 1 <;> simp [← square]
        ring
  · exact Or.inl (funext nonzero)

end MathTraverse.Dalembert
