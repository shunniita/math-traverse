module

public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
namespace MathTraverse.RsaArithmetic

private theorem prime_power_period {p m k : ℕ} (prime : p.Prime) : m ^ (1 + k * (p - 1)) ≡ m [MOD p] := by
  let : Fact p.Prime := ⟨prime⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow]
  by_cases zero : (m : ZMod p) = 0
  · rw [zero, zero_pow (by omega)]
  · rw [pow_add, pow_one, mul_comm k (p - 1), pow_mul, ZMod.pow_card_sub_one_eq_one zero, one_pow, mul_one]

theorem rsa_round_trip {p q e d m k : ℕ} (primeP : p.Prime) (primeQ : q.Prime) (distinct : p ≠ q)
    (exponents : e * d = 1 + k * ((p - 1) * (q - 1))) : (m ^ e) ^ d ≡ m [MOD p * q] := by
  rw [← pow_mul, exponents, ← Nat.modEq_and_modEq_iff_modEq_mul (primeP.coprime_iff_not_dvd.mpr ?_)]
  · constructor
    · rw [show k * ((p - 1) * (q - 1)) = (k * (q - 1)) * (p - 1) by ring]
      exact prime_power_period primeP
    · rw [show k * ((p - 1) * (q - 1)) = (k * (p - 1)) * (q - 1) by ring]
      exact prime_power_period primeQ
  · intro divides
    exact distinct ((Nat.prime_dvd_prime_iff_eq primeP primeQ).mp divides)

end MathTraverse.RsaArithmetic
