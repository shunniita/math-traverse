module

public import Archive.Imo.Imo1988Q6
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section
namespace MathTraverse.IntegerTechniques

theorem square_residues_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have bound := Nat.mod_lt n (by decide : 0 < 4)
  rw [Nat.pow_mod]
  interval_cases n % 4 <;> decide

theorem square_residues_mod_eight (n : ℕ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have bound := Nat.mod_lt n (by decide : 0 < 8)
  rw [Nat.pow_mod]
  interval_cases n % 8 <;> decide

theorem padic_value_product {p : ℕ} [Fact p.Prime] {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt p (a * b) = padicValInt p a + padicValInt p b :=
  padicValInt.mul ha hb

theorem lifting_the_exponent {p : ℕ} (prime : p.Prime) (odd : Odd p) {a b : ℤ}
    (congruent : (p : ℤ) ∣ a - b) (coprime : ¬(p : ℤ) ∣ a) (n : ℕ) :
    emultiplicity (p : ℤ) (a ^ n - b ^ n) = emultiplicity (p : ℤ) (a - b) + emultiplicity p n :=
  Int.emultiplicity_pow_sub_pow prime odd congruent coprime n

theorem infinite_descent {P : ℕ → Prop} (descends : ∀ n, P n → ∃ k < n, P k) : ¬ ∃ n, P n := by
  classical
  intro witness
  obtain ⟨k, smaller, satisfies⟩ := descends (Nat.find witness) (Nat.find_spec witness)
  exact (Nat.not_lt_of_ge (Nat.find_min' witness satisfies)) smaller

theorem vieta_jumping_square {a b : ℕ} (divides : a * b + 1 ∣ a ^ 2 + b ^ 2) :
    ∃ d : ℕ, d ^ 2 = (a ^ 2 + b ^ 2) / (a * b + 1) :=
  imo1988_q6 divides

theorem unit_order_divides_exponent {m n : ℕ} (a : (ZMod m)ˣ) (power : a ^ n = 1) : orderOf a ∣ n :=
  orderOf_dvd_of_pow_eq_one power

theorem mersenne_prime_divisor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (divides : q ∣ 2 ^ p - 1) :
    p ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨hp⟩
  have natPower : 1 ≤ 2 ^ p := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) p)
  have identity : (2 : ZMod q) ^ p = 1 := by
    have zero : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr divides
    simpa only [Nat.cast_sub natPower, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] using zero
  have notOne : (2 : ZMod q) ≠ 1 := by
    intro eq
    have same := sub_eq_zero.mpr eq
    rw [show (2 : ZMod q) - 1 = 1 by ring] at same
    exact one_ne_zero same
  have nonzero : (2 : ZMod q) ≠ 0 := by
    intro zero
    rw [zero, zero_pow hp.ne_zero] at identity
    exact zero_ne_one identity
  have order : orderOf (2 : ZMod q) = p := orderOf_eq_prime identity notOne
  rw [← order]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nonzero)

end MathTraverse.IntegerTechniques
