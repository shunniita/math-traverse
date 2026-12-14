module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

namespace MathTraverse.Euler

open NormedSpace

theorem complex_exponential_series (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / n.factorial) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact expSeries_div_hasSum_exp z

theorem complex_exponential_add (z w : ℂ) : Complex.exp z * Complex.exp w = Complex.exp (z + w) :=
  (Complex.exp_add z w).symm

theorem complex_exponential_extends_real (x : ℝ) : Complex.exp (x : ℂ) = (Real.exp x : ℂ) :=
  (Complex.ofReal_exp x).symm

theorem euler_formula_complex (z : ℂ) :
    Complex.exp (z * Complex.I) = Complex.cos z + Complex.sin z * Complex.I := by
  let summand (n : ℕ) : ℂ := (z * Complex.I) ^ n / ↑(Nat.factorial n)
  have complete : HasSum summand (Complex.exp (z * Complex.I)) := complex_exponential_series (z * Complex.I)
  have even : HasSum (fun n => summand (2 * n)) (Complex.cos z) := Complex.hasSum_cos' z
  have odd : HasSum (fun n => summand (2 * n + 1)) (Complex.sin z * Complex.I) := by
    simpa only [summand, div_mul_cancel₀ _ Complex.I_ne_zero] using
      (Complex.hasSum_sin' z).mul_right Complex.I
  exact complete.tsum_eq.symm.trans (even.even_add_odd odd).tsum_eq

theorem euler_formula (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [euler_formula_complex, Complex.ofReal_cos, Complex.ofReal_sin]

theorem euler_identity : Complex.exp ((Real.pi : ℂ) * Complex.I) + 1 = 0 := by
  rw [euler_formula, Real.cos_pi, Real.sin_pi]
  simp

end MathTraverse.Euler
