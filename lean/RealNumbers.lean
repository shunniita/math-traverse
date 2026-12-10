module

public import Mathlib.Analysis.Real.Sqrt
public import Irrationality

@[expose] public section

namespace MathTraverse.RealNumbers

theorem real_sqrt_exists (a : ℝ) (ha : 0 ≤ a) :
    ∃ x : ℝ, 0 ≤ x ∧ x ^ 2 = a :=
  ⟨Real.sqrt a, Real.sqrt_nonneg a, Real.sq_sqrt ha⟩

theorem rationally_dense {x y : ℝ} (h : x < y) :
    ∃ q : ℚ, x < (q : ℝ) ∧ (q : ℝ) < y :=
  exists_rat_btwn h

theorem archimedean (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) :=
  exists_nat_gt x

theorem least_upper_bound {s : Set ℝ} (hs : s.Nonempty) (h : BddAbove s) :
    ∃ p, IsLUB s p :=
  ⟨sSup s, isLUB_csSup hs h⟩

theorem sqrt_two_ne_ratio (p q : Int) (hq : q ≠ 0) :
    Real.sqrt 2 ≠ (p : ℝ) / (q : ℝ) := by
  intro h
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have he := congrArg (fun x : ℝ => x ^ 2) ((eq_div_iff hn).mp h)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at he
  apply integer_ratio_square_ne_two p q hq
  have ht : (p : ℝ) * (p : ℝ) = 2 * ((q : ℝ) * (q : ℝ)) := by
    simpa only [pow_two] using he.symm
  exact_mod_cast ht

theorem sqrt_two_not_rational (q : ℚ) : Real.sqrt 2 ≠ (q : ℝ) := by
  rw [Rat.cast_def, ← Int.cast_natCast]
  apply sqrt_two_ne_ratio
  exact_mod_cast q.den_nz

end MathTraverse.RealNumbers
