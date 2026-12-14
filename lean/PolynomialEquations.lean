module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace MathTraverse.PolynomialEquations

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

theorem division_with_remainder {K : Type*} [Field K] (f g : Polynomial K) (nonzero : g ≠ 0) :
    ∃! qr : Polynomial K × Polynomial K, f = g * qr.1 + qr.2 ∧ qr.2.degree < g.degree := by
  refine ⟨⟨f / g, f % g⟩, ⟨?_, Polynomial.degree_mod_lt _ nonzero⟩, ?_⟩
  · rw [add_comm]
    exact (EuclideanDomain.mod_add_div f g).symm
  · rintro ⟨q, r⟩ ⟨equation, small⟩
    have expected : f = g * (f / g) + f % g := by rw [add_comm]; exact (EuclideanDomain.mod_add_div f g).symm
    have difference : g * (q - f / g) = f % g - r := by
      calc
        _ = (g * q + r) - (g * (f / g) + f % g) + (f % g - r) := by ring
        _ = _ := by rw [← equation, ← expected, sub_self, zero_add]
    have quotient : q = f / g := by
      by_contra different
      have differenceNonzero := sub_ne_zero.mpr different
      have degreeCompare : g.degree ≤ (g * (q - f / g)).degree := by
        rw [degree_mul, degree_eq_natDegree nonzero, degree_eq_natDegree differenceNonzero, ← Nat.cast_add]
        exact_mod_cast Nat.le_add_right g.natDegree (q - f / g).natDegree
      have degreeSmall : (f % g - r).degree < g.degree :=
        (degree_sub_le _ _).trans_lt (max_lt (Polynomial.degree_mod_lt _ nonzero) small)
      rw [difference] at degreeCompare
      exact (not_lt_of_ge degreeCompare) degreeSmall
    have remainder : r = f % g := by
      rw [quotient] at equation
      exact add_left_cancel (equation.symm.trans expected)
    exact Prod.ext quotient remainder

theorem remainder_at_root {K : Type*} [Field K] (f : Polynomial K) (a : K) :
    f % (X - C a) = C (f.eval a) := Polynomial.mod_X_sub_C_eq_C_eval f a

theorem factor_iff_root {K : Type*} [Field K] (f : Polynomial K) (a : K) :
    X - C a ∣ f ↔ f.eval a = 0 := Polynomial.dvd_iff_isRoot

theorem factorization_over_field {K : Type*} [Field K] {f : Polynomial K} (nonzero : f ≠ 0) :
    ∃ parts : Multiset (Polynomial K), (∀ g ∈ parts, Irreducible g) ∧ Associated parts.prod f ∧
      ∀ other : Multiset (Polynomial K), (∀ g ∈ other, Irreducible g) → Associated other.prod f →
        other.map Associates.mk = parts.map Associates.mk := by
  refine ⟨factors f, irreducible_of_factor, factors_prod nonzero, ?_⟩
  intro other irreducibles eq
  exact Associates.rel_associated_iff_map_eq_map.mp
    (factors_unique irreducibles irreducible_of_factor (eq.trans (factors_prod nonzero).symm))

theorem rational_root_divisibility {f : Polynomial ℤ} {q : ℚ} (root : aeval q f = 0) :
    q.num ∣ f.coeff 0 ∧ (q.den : ℤ) ∣ f.leadingCoeff := by
  let denominator : nonZeroDivisors ℤ := ⟨q.den, mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast q.den_ne_zero)⟩
  have reduced : IsRelPrime q.num (denominator : ℤ) := by
    change IsRelPrime q.num (q.den : ℤ)
    exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced)).isRelPrime
  have ratio : IsLocalization.mk' ℚ q.num denominator = q := by
    rw [IsFractionRing.mk'_eq_div]
    change (q.num : ℚ) / ((q.den : ℤ) : ℚ) = q
    simpa only [Int.cast_natCast] using q.num_div_den
  obtain ⟨num, den⟩ := IsFractionRing.num_den_unique ℤ q q.num denominator reduced ratio
  exact ⟨num.symm.dvd.trans (num_dvd_of_is_root root), den.symm.dvd.trans (den_dvd_of_is_root root)⟩

theorem eisenstein_over_rationals {f : Polynomial ℤ} {p : ℤ} (prime : Prime p) (degree : 0 < f.natDegree)
    (divides : ∀ i < f.natDegree, p ∣ f.coeff i) (leading : ¬ p ∣ f.leadingCoeff)
    (constant : ¬ p ^ 2 ∣ f.coeff 0) : Irreducible (f.map (algebraMap ℤ ℚ)) := by
  have coefficient (i : ℕ) : f.coeff i = f.content * f.primPart.coeff i := by
    nth_rw 1 [f.eq_C_content_mul_primPart]
    rw [coeff_C_mul]
  have leadCoefficient : f.leadingCoeff = f.content * f.primPart.leadingCoeff := by
    calc
      f.leadingCoeff = f.coeff f.natDegree := (coeff_natDegree).symm
      _ = f.content * f.primPart.coeff f.natDegree := coefficient _
      _ = _ := by rw [← f.natDegree_primPart, coeff_natDegree]
  have contentNondivisible : ¬ p ∣ f.content := fun hd => leading (by
    rw [leadCoefficient]
    exact hd.trans (dvd_mul_right _ _))
  have primDegree : 0 < f.primPart.natDegree := by rwa [f.natDegree_primPart]
  have criterion : f.primPart.IsEisensteinAt (Ideal.span {p}) := by
    constructor
    · rw [Ideal.mem_span_singleton]
      intro hd
      apply leading
      rw [leadCoefficient]
      exact dvd_mul_of_dvd_right hd _
    · intro i hi
      rw [Ideal.mem_span_singleton]
      have hd : p ∣ f.content * f.primPart.coeff i := by
        rw [← coefficient]
        exact divides i (f.natDegree_primPart ▸ hi)
      exact (prime.dvd_mul.mp hd).resolve_left contentNondivisible
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro hd
      exact constant (by rw [coefficient]; exact dvd_mul_of_dvd_right hd _)
  have primitive := f.isPrimitive_primPart
  have irreducible := criterion.irreducible (Ideal.isPrime_span_singleton_of_prime prime) primitive primDegree
  have overQ := (primitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp irreducible
  have fNonzero : f ≠ 0 := fun h => by rw [h, natDegree_zero] at degree; exact (lt_irrefl 0) degree
  have contentNonzero : f.content ≠ 0 := fun h => fNonzero (content_eq_zero_iff.mp h)
  have castNonzero : algebraMap ℤ ℚ f.content ≠ 0 := by
    simpa only [map_zero] using (FaithfulSMul.algebraMap_injective ℤ ℚ).ne contentNonzero
  have unit : IsUnit (C (algebraMap ℤ ℚ f.content)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr castNonzero)
  nth_rw 1 [f.eq_C_content_mul_primPart]
  rw [Polynomial.map_mul, map_C, irreducible_isUnit_mul unit]
  exact overQ

theorem complex_polynomial_has_root {f : Polynomial ℂ} (nonconstant : f.natDegree ≠ 0) :
    ∃ z : ℂ, f.eval z = 0 := by
  have degreeNonzero : f.degree ≠ 0 := fun zero => nonconstant (by simp [natDegree, zero])
  obtain ⟨z, root⟩ := IsAlgClosed.exists_root f degreeNonzero
  exact ⟨z, root⟩

theorem complex_root_count (f : Polynomial ℂ) : f.roots.card = f.natDegree :=
  (IsAlgClosed.splits f).natDegree_eq_card_roots.symm

theorem vieta_coefficients (f : Polynomial ℂ) {k : ℕ} (bound : k ≤ f.natDegree) :
    f.coeff k = f.leadingCoeff * (-1) ^ (f.natDegree - k) * f.roots.esymm (f.natDegree - k) :=
  Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits f) bound

theorem symmetric_polynomial_expression {R : Type*} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin n) R)
    (symmetric : f.IsSymmetric) :
    ∃! g : MvPolynomial (Fin n) R,
      MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) R (i.val + 1)) g = f := by
  let target : MvPolynomial.symmetricSubalgebra (Fin n) R := ⟨f, symmetric⟩
  let e := MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
  have identity (g : MvPolynomial (Fin n) R) :
      (e g).val = MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) R (i.val + 1)) g :=
    MvPolynomial.esymmAlgHom_apply _
  refine ⟨e.symm target, ?_, ?_⟩
  · exact (identity (e.symm target)).symm.trans (congrArg Subtype.val (e.apply_symm_apply target))
  · intro g same
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext ((identity g).trans same)

theorem binomial_theorem {R : Type*} [CommSemiring R] (a b : R) (n : ℕ) :
    (a + b) ^ n = ∑ k ∈ Finset.range (n + 1), a ^ (n - k) * b ^ k * (n.choose k : R) := by
  rw [add_comm a b, add_pow]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem cubic_depression (a b c t : ℂ) :
    (t - a / 3) ^ 3 + a * (t - a / 3) ^ 2 + b * (t - a / 3) + c =
      t ^ 3 + (b - a ^ 2 / 3) * t + (2 * a ^ 3 / 27 - a * b / 3 + c) := by
  ring

theorem cardano_depressed_cubic {p q t d : ℂ} (square : d ^ 2 = q ^ 2 / 4 - p ^ 3 / 27) :
    t ^ 3 = p * t + q ↔
      ∃ u v : ℂ, t = u + v ∧ 3 * u * v = p ∧ u ^ 3 = q / 2 + d ∧ v ^ 3 = q / 2 - d := by
  constructor
  · intro equation
    let quadratic : Polynomial ℂ := X ^ 2 - C t * X + C (p / 3)
    have degree : quadratic.natDegree = 2 := by
      have linear : (C (-t) * X + C (p / 3)).natDegree ≤ 1 := by
        apply (natDegree_add_le _ _).trans
        apply max_le
        · simpa only [pow_one] using natDegree_C_mul_X_pow_le (-t) 1
        · simp
      have smaller : (C (-t) * X + C (p / 3)).natDegree < ((X : Polynomial ℂ) ^ 2).natDegree := by
        rw [natDegree_X_pow]
        omega
      rw [show quadratic = X ^ 2 + (C (-t) * X + C (p / 3)) by
        simp only [quadratic, sub_eq_add_neg, map_neg, neg_mul, add_assoc],
        natDegree_add_eq_left_of_natDegree_lt smaller, natDegree_X_pow]
    obtain ⟨u, root⟩ := complex_polynomial_has_root (f := quadratic) (by rw [degree]; decide)
    have quad : u ^ 2 - t * u + p / 3 = 0 := by simpa [quadratic] using root
    let v := t - u
    have uv : u * v = p / 3 := calc
      _ = p / 3 - (u ^ 2 - t * u + p / 3) := by unfold v; ring
      _ = _ := by rw [quad, sub_zero]
    have scaled : 3 * u * v = p := by rw [mul_assoc, uv]; ring
    have decomposed : t = u + v := by unfold v; ring
    have sum : u ^ 3 + v ^ 3 = q := by
      calc
        _ = (u + v) ^ 3 - (3 * u * v) * (u + v) := by ring
        _ = _ := by rw [scaled, ← decomposed, equation]; ring
    have product : u ^ 3 * v ^ 3 = (p / 3) ^ 3 := by rw [← mul_pow, uv]
    have rootOfResolvent : (u ^ 3 - (q / 2 + d)) * (u ^ 3 - (q / 2 - d)) = 0 := by
      calc
        _ = u ^ 3 * (u ^ 3 + v ^ 3 - q) + (q ^ 2 / 4 - d ^ 2 - u ^ 3 * v ^ 3) := by ring
        _ = _ := by rw [sum, square, product]; ring
    rcases mul_eq_zero.mp rootOfResolvent with first | second
    · have uCube := sub_eq_zero.mp first
      have vCube : v ^ 3 = q / 2 - d := by rw [uCube] at sum; linear_combination sum
      exact ⟨u, v, decomposed, scaled, uCube, vCube⟩
    · have uCube := sub_eq_zero.mp second
      have vCube : v ^ 3 = q / 2 + d := by rw [uCube] at sum; linear_combination sum
      refine ⟨v, u, decomposed.trans (add_comm u v), ?_, vCube, uCube⟩
      rw [mul_right_comm]
      exact scaled
  · rintro ⟨u, v, eq, prod, first, second⟩
    calc
      t ^ 3 = u ^ 3 + v ^ 3 + (3 * u * v) * t := by rw [eq]; ring
      _ = p * t + q := by rw [prod, first, second]; ring

end MathTraverse.PolynomialEquations
