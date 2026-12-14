module

public import FieldExtensions
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Sylow

@[expose] public section
namespace MathTraverse.QuadraticGalois

open Polynomial IntermediateField

private theorem quadratic_extension_range {F E : Type*} [Field F] [Field E] [Algebra F E]
    (rank : Module.finrank F E = 2) (embedding : E →+* ℂ) {S : Subfield ℂ}
    (closed : ∀ {z : ℂ}, z ^ 2 ∈ S → z ∈ S)
    (lower : ∀ u : F, embedding (algebraMap F E u) ∈ S) (x : E) : embedding x ∈ S := by
  let : Module.Finite F E := Module.finite_of_finrank_pos (by rw [rank]; decide)
  have integral : IsIntegral F x := IsIntegral.of_finite F x
  have degreeBound := (minpoly.natDegree_le (A := F) x).trans_eq rank
  have cases : (minpoly F x).natDegree = 1 ∨ (minpoly F x).natDegree = 2 := by
    have := minpoly.natDegree_pos integral
    omega
  rcases cases with linear | quadratic
  · obtain ⟨a, eq⟩ := minpoly.mem_range_of_degree_eq_one F x
      (show (minpoly F x).degree = 1 by rw [degree_eq_natDegree (minpoly.ne_zero integral), linear]; rfl)
    rw [← eq]
    exact lower a
  let a := (minpoly F x).coeff 1
  let b := (minpoly F x).coeff 0
  have polynomial : minpoly F x = X ^ 2 + C a * X + C b := by
    ext i
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    by_cases small : i ≤ 2
    · interval_cases i
      · simp [b]
      · simp [a]
      · have leading := (minpoly.monic integral).leadingCoeff
        rw [leadingCoeff, quadratic] at leading
        simpa using leading
    · have coefficientZero := coeff_eq_zero_of_natDegree_lt (p := minpoly F x) (show (minpoly F x).natDegree < i by omega)
      simp [coefficientZero, show i ≠ 2 by omega, show i ≠ 1 by omega, show i ≠ 0 by omega]
  have root := minpoly.aeval F x
  rw [polynomial] at root
  let A := embedding (algebraMap F E a)
  let B := embedding (algebraMap F E b)
  let z := embedding x
  have relation : z ^ 2 + A * z + B = 0 := by
    simpa [a, b, z, A, B] using congrArg embedding root
  have sq : (2 * z + A) ^ 2 = A ^ 2 - 4 * B := by linear_combination 4 * relation
  have four : (4 : ℂ) ∈ S := by norm_num
  have two : (2 : ℂ) ∈ S := by norm_num
  have shifted : 2 * z + A ∈ S := by
    apply closed
    rw [sq]
    exact sub_mem (pow_mem (lower a) 2) (mul_mem four (lower b))
  have value : z = (2 * z + A - A) / 2 := by ring
  change z ∈ S
  rw [value]
  exact div_mem (sub_mem shifted (lower a)) two

theorem galois_power_of_two_range {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (embedding : E →ₐ[ℚ] ℂ) {k : ℕ} (rank : Module.finrank ℚ E = 2 ^ k) {S : Subfield ℂ}
    (closed : ∀ {z : ℂ}, z ^ 2 ∈ S → z ∈ S) (x : E) : embedding x ∈ S := by
  have groupCard : Nat.card Gal(E/ℚ) = 2 ^ k := (IsGalois.card_aut_eq_finrank ℚ E).trans rank
  have tower (gap : ℕ) : ∀ (i : ℕ) (H : Subgroup Gal(E/ℚ)), i + gap = k → Nat.card H = 2 ^ i →
      ∀ y : fixedField H, embedding (y : E) ∈ S := by
    induction gap with
    | zero =>
        intro i H index size y
        have whole : H = ⊤ := (Subgroup.card_eq_iff_eq_top (H := H)).mp
          (size.trans (by rw [groupCard, show i = k by omega]))
        have q : (y : E) ∈ (⊥ : IntermediateField ℚ E) := by simpa [whole] using y.property
        obtain ⟨q, eq⟩ := IntermediateField.mem_bot.mp q
        rw [← eq, AlgHom.commutes]
        exact SubfieldClass.ratCast_mem S q
    | succ gap ih =>
        intro i H index size y
        have small : Nat.card H ∣ 2 ^ (i + 1) := by rw [size]; exact pow_dvd_pow _ (by omega)
        have large : 2 ^ (i + 1) ∣ Nat.card (⊤ : Subgroup Gal(E/ℚ)) := by
          rw [Subgroup.card_top, groupCard]
          exact pow_dvd_pow _ (by omega)
        obtain ⟨K, sizeK, leK, _⟩ := Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_two small large (le_top : H ≤ ⊤)
        have Kcovered := ih (i + 1) K (by omega) sizeK
        have inclusion : fixedField K ≤ fixedField H := fixedField_antitone leK
        let : Algebra (fixedField K) (fixedField H) := (IntermediateField.inclusion inclusion).toAlgebra
        let : IsScalarTower (fixedField K) (fixedField H) E := IsScalarTower.of_algebraMap_eq' rfl
        have towerRank := Module.finrank_mul_finrank (fixedField K) (fixedField H) E
        rw [finrank_fixedField_eq_card, finrank_fixedField_eq_card, size, sizeK, pow_succ] at towerRank
        have relativeDegree : Module.finrank (fixedField K) (fixedField H) = 2 :=
          Nat.eq_of_mul_eq_mul_right (by positivity) (towerRank.trans (Nat.mul_comm _ _))
        exact quadratic_extension_range relativeDegree (embedding.toRingHom.comp (fixedField H).val.toRingHom)
          closed Kcovered y
  have bottom : Nat.card (⊥ : Subgroup Gal(E/ℚ)) = 2 ^ 0 := by simp
  exact tower k 0 ⊥ (zero_add k) bottom ⟨x, by simp⟩

end MathTraverse.QuadraticGalois
