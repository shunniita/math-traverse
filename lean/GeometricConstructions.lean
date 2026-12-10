module

public import PolynomialEquations
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace MathTraverse.GeometricConstructions

open Polynomial IntermediateField Real

private noncomputable def cubePolynomial (A : Type*) [Ring A] : Polynomial A := X ^ 3 - C 2

private theorem cubePolynomial_irreducible : Irreducible (cubePolynomial ℚ) := by
  have degree : (cubePolynomial ℤ).natDegree = 3 := natDegree_X_pow_sub_C 2
  have monic : (cubePolynomial ℤ).Monic := monic_X_pow_sub_C 2 (by decide)
  have irreducible := PolynomialEquations.eisenstein_over_rationals (f := cubePolynomial ℤ) (p := (2 : ℤ))
    Int.prime_two (by rw [degree]; decide) (by
      intro i hi
      rw [degree] at hi
      interval_cases i <;> norm_num [cubePolynomial, coeff_X_pow, coeff_C])
    (by rw [monic.leadingCoeff]; norm_num)
    (by norm_num [cubePolynomial, coeff_X_pow, coeff_C])
  simpa [cubePolynomial, C_ofNat] using irreducible

private noncomputable def thirdAnglePolynomial (A : Type*) [Ring A] : Polynomial A :=
  X ^ 3 - C 3 * X - 1

private theorem thirdAngle_monic {A : Type*} [Ring A] [Nontrivial A] : (thirdAnglePolynomial A).Monic := by
  unfold thirdAnglePolynomial
  monicity!

private theorem thirdAngle_degree {A : Type*} [Ring A] [Nontrivial A] : (thirdAnglePolynomial A).natDegree = 3 := by
  unfold thirdAnglePolynomial
  compute_degree!

private theorem thirdAngle_irreducible : Irreducible (thirdAnglePolynomial ℚ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [thirdAngle_degree]
    decide
  · intro q root
    have polynomialMap : (thirdAnglePolynomial ℤ).map (algebraMap ℤ ℚ) = thirdAnglePolynomial ℚ := by
      simp [thirdAnglePolynomial, C_ofNat]
    have rootInt : aeval q (thirdAnglePolynomial ℤ) = 0 := by
      rw [aeval_def, ← eval_map, polynomialMap]
      exact root
    obtain ⟨numDvd, denDvd⟩ := PolynomialEquations.rational_root_divisibility rootInt
    rw [thirdAngle_monic.leadingCoeff] at denDvd
    have denominator : q.den = 1 := by
      exact Nat.dvd_one.mp (by exact_mod_cast denDvd)
    have numerator : q.num ∣ (-1 : ℤ) := by
      simpa [thirdAnglePolynomial, coeff_X_pow, coeff_mul_X] using numDvd
    have numeratorUnit : IsUnit q.num := isUnit_of_dvd_unit numerator (isUnit_one.neg)
    have ratio : (q.num : ℚ) = q := by simpa [denominator] using q.num_div_den
    rcases Int.isUnit_iff.mp numeratorUnit with positive | negative
    · rw [← ratio, positive] at rootInt
      norm_num [thirdAnglePolynomial, aeval_def] at rootInt
    · rw [← ratio, negative] at rootInt
      norm_num [thirdAnglePolynomial, aeval_def] at rootInt

private theorem cubic_root_outside_power_of_two_field {F : IntermediateField ℚ ℝ} {x : ℝ}
    {f : Polynomial ℚ} (monic : f.Monic) (irreducible : Irreducible f) (degree : f.natDegree = 3)
    (root : aeval x f = 0) {k : ℕ} (rank : Module.finrank ℚ F = 2 ^ k) : x ∉ F := by
  intro member
  have integral : IsIntegral ℚ x := ⟨f, monic, root⟩
  have minimal : minpoly ℚ x = f := (minpoly.eq_of_irreducible_of_monic irreducible root monic).symm
  have divides := finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr member)
  rw [adjoin.finrank integral, minimal, degree, rank] at divides
  exact (by decide : ¬(3 : ℕ) ∣ 2) ((by decide : (3 : ℕ).Prime).dvd_of_dvd_pow divides)

theorem adjoining_square_root_preserves_power_of_two_degree {K : Type*} [Field K] [Algebra ℚ K]
    (F : IntermediateField ℚ K) {x : K}
    (square : x ^ 2 ∈ F) {k : ℕ} (rank : Module.finrank ℚ F = 2 ^ k) :
    ∃ j : ℕ, Module.finrank ℚ ((F⟮x⟯).restrictScalars ℚ) = 2 ^ j := by
  let p : Polynomial F := X ^ 2 - C ⟨x ^ 2, square⟩
  have monic : p.Monic := monic_X_pow_sub_C _ (by decide)
  have root : aeval x p = 0 := by simp [p]
  have integral : IsIntegral F x := ⟨p, monic, root⟩
  let : FiniteDimensional F F⟮x⟯ := adjoin.finiteDimensional integral
  have stepBound : Module.finrank F F⟮x⟯ ≤ 2 := by
    rw [adjoin.finrank integral]
    exact (natDegree_le_of_dvd (minpoly.dvd F x root) monic.ne_zero).trans_eq (natDegree_X_pow_sub_C _)
  have stepPositive : 0 < Module.finrank F F⟮x⟯ := Module.finrank_pos
  have step : Module.finrank F F⟮x⟯ = 1 ∨ Module.finrank F F⟮x⟯ = 2 := by omega
  have tower : Module.finrank ℚ F * Module.finrank F F⟮x⟯ =
      Module.finrank ℚ ((F⟮x⟯).restrictScalars ℚ) :=
    Module.finrank_mul_finrank ℚ F ((F⟮x⟯).restrictScalars ℚ)
  rcases step with one | two
  · exact ⟨k, by simpa only [rank, one, mul_one] using tower.symm⟩
  · exact ⟨k + 1, by simpa only [rank, two, pow_succ] using tower.symm⟩

theorem cube_doubling_degree_obstruction (F : IntermediateField ℚ ℝ) {k : ℕ}
    (rank : Module.finrank ℚ F = 2 ^ k) {x : ℝ} (cube : x ^ 3 = 2) : x ∉ F := by
  apply cubic_root_outside_power_of_two_field (f := cubePolynomial ℚ)
    (monic_X_pow_sub_C 2 (by decide)) cubePolynomial_irreducible (natDegree_X_pow_sub_C 2) _ rank
  simp [cubePolynomial, cube]

theorem sixty_degree_trisection_degree_obstruction (F : IntermediateField ℚ ℝ) {k : ℕ}
    (rank : Module.finrank ℚ F = 2 ^ k) : cos (π / 9) ∉ F := by
  intro member
  have double : 2 * cos (π / 9) ∈ F := mul_mem (by norm_num) member
  have root : aeval (2 * cos (π / 9)) (thirdAnglePolynomial ℚ) = 0 := by
    have triple := cos_three_mul (π / 9)
    rw [show 3 * (π / 9) = π / 3 by ring, cos_pi_div_three] at triple
    simp only [thirdAnglePolynomial, map_sub, map_pow, map_mul, aeval_X, map_ofNat, map_one]
    linear_combination -2 * triple
  exact cubic_root_outside_power_of_two_field thirdAngle_monic thirdAngle_irreducible thirdAngle_degree
    root rank double

end MathTraverse.GeometricConstructions
