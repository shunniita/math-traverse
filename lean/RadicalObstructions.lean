module

public import Archive.Wiedijk100Theorems.AbelRuffini

@[expose] public section
namespace MathTraverse.RadicalObstructions

open Polynomial

theorem quintic_example_not_solvable_by_radicals {x : ℂ} (root : x ^ 5 - 4 * x + 2 = 0) :
    x ∉ solvableByRad ℚ ℂ := by
  apply AbelRuffini.not_solvable_by_rad' x
  simpa [AbelRuffini.Φ] using root

theorem exists_polynomial_with_nonradical_root (n : ℕ) (degree : 5 ≤ n) :
    ∃ p : Polynomial ℚ, p.Monic ∧ p.natDegree = n ∧ ∃ x : ℂ, aeval x p = 0 ∧ x ∉ solvableByRad ℚ ℂ := by
  let q := AbelRuffini.Φ ℚ 4 2
  have monic : q.Monic := AbelRuffini.monic_Phi 4 2
  obtain ⟨x, root⟩ := (IsAlgClosed.splits (AbelRuffini.Φ ℂ 4 2)).exists_eval_eq_zero (by simp [AbelRuffini.degree_Phi])
  have rootQ : aeval x q = 0 := by
    rw [← AbelRuffini.map_Phi 4 2 (algebraMap ℚ ℂ), eval_map] at root
    exact root
  refine ⟨X ^ (n - 5) * q, (monic_X_pow _).mul monic, ?_, x, ?_, AbelRuffini.not_solvable_by_rad' x rootQ⟩
  · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) monic.ne_zero, natDegree_X_pow,
      show q.natDegree = 5 from AbelRuffini.natDegree_Phi 4 2]
    exact Nat.sub_add_cancel degree
  · rw [map_mul, rootQ, mul_zero]

end MathTraverse.RadicalObstructions
