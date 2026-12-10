module

public import Series
public import Derivatives
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace MathTraverse.Exponential

open Filter Finset NormedSpace MathTraverse.Limits MathTraverse.Series
open scoped Topology Nat

theorem compound_limit (x : ℝ) :
    SequenceConverges (fun n : ℕ => (1 + x / ((n : ℝ) + 1)) ^ (n + 1)) (Real.exp x) := by
  rcases eq_or_ne x 0 with rfl | nonzero
  · apply sequenceConverges_iff_tendsto.mpr
    simpa only [zero_div, add_zero, one_pow, Real.exp_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  let step (n : ℕ) := x / ((n : ℝ) + 1)
  have steps : Tendsto step atTop (𝓝 0) := by
    simpa only [step, div_eq_mul_inv, one_mul, mul_zero] using
      (sequenceConverges_iff_tendsto.mp reciprocal_succ_converges).const_mul x
  have punctured : Tendsto step atTop (𝓝[≠] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨steps, Eventually.of_forall fun n => div_ne_zero nonzero (by positivity)⟩
  have derivative : HasDerivAt Real.log 1 1 := by simpa using (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0))
  have logSlope : Tendsto (fun h : ℝ => Real.log (1 + h) / h) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa only [smul_eq_mul, Real.log_one, sub_zero, div_eq_mul_inv, mul_comm] using derivative.tendsto_slope_zero
  have logLimit : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.log (1 + step n)) atTop (𝓝 x) := by
    have scaled := (logSlope.comp punctured).const_mul x
    rw [mul_one] at scaled
    apply scaled.congr'
    exact Eventually.of_forall (fun n => by
      change x * (Real.log (1 + step n) / step n) = ((n : ℝ) + 1) * Real.log (1 + step n)
      have m : (n : ℝ) + 1 ≠ 0 := by positivity
      unfold step
      field_simp [nonzero, m])
  have base : ∀ᶠ n in atTop, 0 < 1 + step n := by
    have limit : Tendsto (fun n : ℕ => 1 + step n) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add steps
    exact limit.eventually_const_lt zero_lt_one
  apply sequenceConverges_iff_tendsto.mpr
  have result := (Real.continuous_exp.continuousAt (x := x)).tendsto.comp logLimit
  refine result.congr' (base.mono (fun n hn => ?_))
  change Real.exp (((n : ℝ) + 1) * Real.log (1 + step n)) = (1 + step n) ^ (n + 1)
  rw [← Nat.cast_succ, Real.exp_natCast_mul, Real.exp_log hn]

theorem compound_amount_strictMono :
    StrictMono (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  let s : ℝ := (n : ℝ) + 2
  let p := 1 + 1 / (s - 1)
  let q := 1 + 1 / s
  have s₂ : 2 ≤ s := by
    dsimp only [s]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have s₀ : 0 < s := by linarith
  have s₁ : 0 < s - 1 := by linarith
  have p₀ : 0 < p := by unfold p; positivity
  have q₀ : 0 < q := by unfold q; positivity
  have factor : q = p * (1 - 1 / s ^ 2) := by
    unfold q p
    field_simp [s₀.ne', s₁.ne']
    ring
  have hsquare : (1 : ℝ) ≤ s ^ 2 := by nlinarith
  have bernoulli := one_add_mul_le_pow (a := -(1 / s ^ 2))
    (show -2 ≤ -(1 / s ^ 2) by
      have h := (div_le_one₀ (pow_pos s₀ 2)).mpr hsquare
      linarith) (n + 1)
  have bound : 1 - (s - 1) / s ^ 2 ≤ (1 - 1 / s ^ 2) ^ (n + 1) := by
    have coe : ((n + 1 : ℕ) : ℝ) = s - 1 := by simp only [Nat.cast_succ, s]; ring
    rw [coe] at bernoulli
    simpa only [← sub_eq_add_neg, mul_neg, mul_one_div] using bernoulli
  have step : q * (1 - (s - 1) / s ^ 2) = 1 + 1 / s ^ 3 := by
    unfold q
    field_simp [s₀.ne']
    ring
  have increase : p ^ (n + 1) < q ^ (n + 2) := calc
    _ = p ^ (n + 1) * 1 := (mul_one _).symm
    _ < p ^ (n + 1) * (1 + 1 / s ^ 3) :=
      mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by positivity)) (pow_pos p₀ _)
    _ = p ^ (n + 1) * (q * (1 - (s - 1) / s ^ 2)) := by rw [step]
    _ ≤ p ^ (n + 1) * (q * (1 - 1 / s ^ 2) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound q₀.le) (pow_nonneg p₀.le _)
    _ = (p * (1 - 1 / s ^ 2)) ^ (n + 1) * q := by rw [mul_pow]; ring
    _ = _ := by rw [← factor, ← pow_succ]
  simpa only [p, q, s, Nat.cast_succ, show ∀ v : ℝ, v + 2 - 1 = v + 1 by intro v; ring,
    show ∀ v : ℝ, v + 1 + 1 = v + 2 by intro v; ring] using increase

theorem compound_amount_lt_three (n : ℕ) : (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) < (3 : ℝ) := by
  have eventual : ∀ᶠ m : ℕ in atTop,
      (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) ≤ (1 + 1 / ((m : ℝ) + 1)) ^ (m + 1) :=
    (eventually_ge_atTop n).mono fun _ h => compound_amount_strictMono.monotone h
  have upper := (abs_le.mp (Real.exp_bound (x := 1) (by norm_num) (n := 4) (by decide))).2
  norm_num [Nat.factorial, sum_range_succ] at upper
  exact (ge_of_tendsto (sequenceConverges_iff_tendsto.mp (compound_limit 1)) eventual).trans_lt (by linarith)

noncomputable def factorialTerm (n : ℕ) : ℝ := 1 / (n ! : ℝ)

theorem factorial_series_has_sum : SeriesConverges factorialTerm (Real.exp 1) := by
  have summable : HasSum factorialTerm (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    change HasSum (fun n : ℕ => 1 / (n ! : ℝ)) (NormedSpace.exp (1 : ℝ))
    simpa only [one_pow] using expSeries_div_hasSum_exp (1 : ℝ)
  exact sequenceConverges_iff_tendsto.mpr summable.tendsto_sum_nat

theorem factorial_series_remainder {n : ℕ} (n₀ : 0 < n) :
    let tail := Real.exp 1 - partialSums factorialTerm (n + 1)
    0 < tail ∧ tail < 1 / ((n ! : ℝ) * (n : ℝ)) := by
  dsimp only
  have sum_le (k : ℕ) : partialSums factorialTerm k ≤ Real.exp 1 := by
    simpa only [partialSums, factorialTerm, one_pow] using Real.sum_le_exp_of_nonneg zero_le_one k
  have strict : partialSums factorialTerm (n + 1) < partialSums factorialTerm (n + 2) := by
    have next := sum_range_succ factorialTerm (n + 1)
    change partialSums factorialTerm ((n + 1) + 1) = partialSums factorialTerm (n + 1) + factorialTerm (n + 1) at next
    rw [show n + 2 = (n + 1) + 1 by omega, next]
    exact lt_add_of_pos_right _ (show 0 < factorialTerm (n + 1) by unfold factorialTerm; positivity)
  have eLower := strict.trans_le (sum_le (n + 2))
  have tail₀ := sub_pos.mpr eLower
  have error : |Real.exp 1 - partialSums factorialTerm (n + 1)| ≤
      ((n + 1).succ : ℝ) / (((n + 1) ! : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    simpa [partialSums, factorialTerm] using Real.exp_bound (x := 1) (by norm_num) (n := n + 1) (Nat.succ_pos n)
  rw [abs_of_pos tail₀] at error
  refine ⟨tail₀, error.trans_lt ?_⟩
  have natPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n₀
  have factPos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [Nat.factorial_succ, Nat.cast_mul]
  push_cast
  apply (div_lt_div_iff₀ (by positivity) (mul_pos factPos natPos)).mpr
  nlinarith only [factPos]

private theorem factorial_partial_scaled (n : ℕ) :
    (n ! : ℝ) * partialSums factorialTerm (n + 1) =
      ((∑ k ∈ range (n + 1), n ! / k ! : ℕ) : ℝ) := by
  rw [partialSums, mul_sum, Nat.cast_sum]
  refine sum_congr rfl (fun k member => ?_)
  have divides := Nat.factorial_dvd_factorial (Nat.lt_succ_iff.mp (mem_range.mp member))
  rw [factorialTerm, mul_one_div]
  exact ((eq_div_iff (by positivity : (k ! : ℝ) ≠ 0)).mpr (by exact_mod_cast Nat.div_mul_cancel divides)).symm

theorem exp_one_irrational : Real.exp 1 ∉ Set.range ((↑) : ℚ → ℝ) := by
  rintro ⟨q, rational⟩
  let n := q.den
  have n₀ : 0 < n := q.den_pos
  have nxt : n - 1 + 1 = n := by omega
  have ncast : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n₀
  have factPos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have identity : (n ! : ℝ) = (n : ℝ) * ((n - 1) ! : ℝ) := by
    conv_lhs => rw [← nxt, Nat.factorial_succ, Nat.cast_mul, nxt]
  have integerScale : (n ! : ℝ) * Real.exp 1 = ((n - 1) ! : ℝ) * (q.num : ℝ) := by
    rw [← rational, Rat.cast_def, identity]
    change (n : ℝ) * ((n - 1) ! : ℝ) * ((q.num : ℝ) / (n : ℝ)) = _
    field_simp [ncast.ne']
  let whole : ℕ := ∑ k ∈ range (n + 1), (n ! / k !)
  let difference : ℤ := ((n - 1) ! : ℤ) * q.num - (whole : ℤ)
  have castIdentity : (difference : ℝ) = (n ! : ℝ) * (Real.exp 1 - partialSums factorialTerm (n + 1)) := by
    rw [mul_sub, integerScale, factorial_partial_scaled]
    simp only [difference, whole, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  obtain ⟨positive, bound⟩ := factorial_series_remainder n₀
  have lo : (0 : ℝ) < (difference : ℝ) := by rw [castIdentity]; exact mul_pos factPos positive
  have hi : (difference : ℝ) < 1 := by
    rw [castIdentity]
    have scaleBound := mul_lt_mul_of_pos_left bound factPos
    have eq : (n ! : ℝ) * (1 / ((n ! : ℝ) * (n : ℝ))) = 1 / (n : ℝ) := by
      field_simp [factPos.ne', ncast.ne']
    rw [eq] at scaleBound
    exact scaleBound.trans_le ((div_le_one₀ ncast).mpr (by exact_mod_cast n₀))
  have integerLo : 0 < difference := by exact_mod_cast lo
  have integerHi : difference < 1 := by exact_mod_cast hi
  omega

theorem exponential_solution {f : ℝ → ℝ} {k : ℝ} (rate : ∀ x, HasDerivAt f (k * f x) x) :
    ∀ x, f x = f 0 * Real.exp (k * x) := by
  let g (x : ℝ) := f x * Real.exp (-(k * x))
  have derivative (x : ℝ) : HasDerivAt g 0 x := by
    have linear : HasDerivAt (fun t : ℝ => k * t) k x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul k
    have inner : HasDerivAt (fun t : ℝ => -(k * t)) (-k) x := by
      exact linear.neg
    have outer := (Real.hasDerivAt_exp (-(k * x))).comp x inner
    have product := (rate x).mul outer
    change HasDerivAt g (k * f x * Real.exp (-(k * x)) + f x * (Real.exp (-(k * x)) * -k)) x at product
    have zero : k * f x * Real.exp (-(k * x)) + f x * (Real.exp (-(k * x)) * -k) = 0 := by ring
    rw [zero] at product
    exact product
  intro x
  have same := Derivatives.constant_of_derivative_zero derivative x 0
  have scaled := congrArg (fun y : ℝ => y * Real.exp (k * x)) same
  dsimp only [g] at scaled
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
    mul_zero, neg_zero, Real.exp_zero, mul_one] at scaled

end MathTraverse.Exponential
