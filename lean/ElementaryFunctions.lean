module

public import FunctionalEquations
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Digits.Lemmas

@[expose] public section
namespace MathTraverse.ElementaryFunctions

open Filter Set
open scoped Topology

def powersWithRationalExponentAtMost (a x : ℝ) : Set ℝ :=
  {y | ∃ q : ℚ, (q : ℝ) ≤ x ∧ y = a ^ (q : ℝ)}

theorem positive_base_exponential_supremum {a : ℝ} (growing : 1 < a) (x : ℝ) :
    a ^ x = sSup (powersWithRationalExponentAtMost a x) := by
  have positive : 0 < a := zero_lt_one.trans growing
  obtain ⟨q₀, _, q₀Below⟩ := exists_rat_btwn (sub_lt_self x zero_lt_one)
  have member : a ^ (q₀ : ℝ) ∈ powersWithRationalExponentAtMost a x := ⟨q₀, q₀Below.le, rfl⟩
  have least : IsLUB (powersWithRationalExponentAtMost a x) (a ^ x) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨q, inside, rfl⟩
      exact (Real.rpow_le_rpow_left_iff growing).mpr inside
    · intro bound upper
      by_contra! strict
      have boundPos := (Real.rpow_pos_of_pos positive _).trans_le (upper member)
      obtain ⟨q, left, right⟩ := exists_rat_btwn ((Real.logb_lt_iff_lt_rpow growing boundPos).mpr strict)
      have larger := (Real.logb_lt_iff_lt_rpow growing boundPos).mp left
      exact (not_lt_of_ge (upper ⟨q, right.le, rfl⟩)) larger
  exact (least.sSup_eq).symm

theorem positive_base_exponential_increasing {a : ℝ} (growing : 1 < a) : StrictMono (fun x : ℝ => a ^ x) :=
  fun _ _ h => (Real.rpow_lt_rpow_left_iff growing).mpr h

theorem positive_base_exponential_decreasing {a : ℝ} (positive : 0 < a) (small : a < 1) :
    StrictAnti (fun x : ℝ => a ^ x) :=
  fun _ _ h => (Real.rpow_lt_rpow_left_iff_of_base_lt_one positive small).mpr h

theorem nth_root_tends_to_one {a : ℝ} (positive : 0 < a) :
    Tendsto (fun n : ℕ => a ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have continuous : ContinuousAt (fun x : ℝ => a ^ x) 0 := (Real.continuous_const_rpow positive.ne').continuousAt
  simpa only [Function.comp_def, Real.rpow_zero] using continuous.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat

theorem real_exponential_laws {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    a ^ (x + y) = a ^ x * a ^ y ∧ (a ^ x) ^ y = a ^ (x * y) ∧ (a * b) ^ x = a ^ x * b ^ x :=
  ⟨Real.rpow_add ha x y, (Real.rpow_mul ha.le x y).symm, Real.mul_rpow ha.le hb.le⟩

theorem exponential_and_logarithm_inverse {a : ℝ} (positive : 0 < a) (nonunit : a ≠ 1) :
    (∀ x : ℝ, Real.logb a (a ^ x) = x) ∧ (∀ y : ℝ, 0 < y → a ^ Real.logb a y = y) :=
  ⟨fun _ => Real.logb_rpow positive nonunit, fun _ hy => Real.rpow_logb positive nonunit hy⟩

theorem positive_base_exponential_range {a : ℝ} (positive : 0 < a) (nonunit : a ≠ 1) :
    Set.range (fun x : ℝ => a ^ x) = Ioi 0 := by
  ext y
  exact ⟨fun ⟨x, value⟩ => value ▸ Real.rpow_pos_of_pos positive x, fun hy =>
    ⟨Real.logb a y, Real.rpow_logb positive nonunit hy⟩⟩

theorem continuous_exponential_determined_by_base {f : ℝ → ℝ} (continuous : Continuous f)
    (law : ∀ x y, f (x + y) = f x * f y) (positive : 0 < f 1) : f = fun x => f 1 ^ x := by
  rw [FunctionalEquations.continuous_multiplicative_exponential continuous law ⟨1, positive.ne'⟩]
  simp only [mul_one, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]

theorem logarithm_laws {b x y : ℝ} (hx : 0 < x) (hy : 0 < y) (c : ℝ) :
    Real.logb b (x * y) = Real.logb b x + Real.logb b y ∧
      Real.logb b (x / y) = Real.logb b x - Real.logb b y ∧ Real.logb b (x ^ c) = c * Real.logb b x :=
  ⟨Real.logb_mul hx.ne' hy.ne', Real.logb_div hx.ne' hy.ne', Real.logb_rpow_eq_mul_logb_of_pos hx⟩

theorem change_logarithm_base {a b x : ℝ} (bPositive : 0 < b) (bNonunit : b ≠ 1) :
    Real.logb a x = Real.logb b x / Real.logb b a := by
  simp only [Real.logb]
  exact (div_div_div_cancel_right₀ (Real.log_ne_zero_of_pos_of_ne_one bPositive bNonunit) _ _).symm

theorem logarithm_limits_for_growing_base {b : ℝ} (growing : 1 < b) :
    Tendsto (Real.logb b) (𝓝[>] 0) atBot ∧ Tendsto (Real.logb b) atTop atTop :=
  ⟨Real.tendsto_logb_nhdsGT_zero growing, Real.tendsto_logb_atTop growing⟩

theorem double_angle_and_half_angle (x : ℝ) :
    Real.sin (2 * x) = 2 * Real.sin x * Real.cos x ∧
      Real.cos (2 * x) = Real.cos x ^ 2 - Real.sin x ^ 2 ∧
      Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 ∧ Real.cos x ^ 2 = (1 + Real.cos (2 * x)) / 2 := by
  refine ⟨Real.sin_two_mul x, Real.cos_two_mul' x, ?_, ?_⟩
  · rw [Real.cos_two_mul_eq_one_sub]
    ring
  · rw [Real.cos_two_mul]
    ring

theorem hyperbolic_identity (x : ℝ) : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x

theorem two_to_the_hundred_decimal_digits : (Nat.digits 10 (2 ^ 100)).length = 31 := by decide +kernel

end MathTraverse.ElementaryFunctions
