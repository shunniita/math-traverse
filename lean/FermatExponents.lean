module

public import Mathlib.NumberTheory.FLT.Four
public import Mathlib.NumberTheory.FLT.Three

@[expose] public section
namespace MathTraverse.FermatExponents

theorem fourth_powers_not_square {a b c : ℤ} (nonzeroA : a ≠ 0) (nonzeroB : b ≠ 0) :
    a ^ 4 + b ^ 4 ≠ c ^ 2 :=
  not_fermat_42 nonzeroA nonzeroB

theorem fermat_exponent_three : FermatLastTheoremFor 3 := fermatLastTheoremThree

theorem fermat_exponent_four : FermatLastTheoremFor 4 := fermatLastTheoremFour

theorem fermat_reduction_to_odd_primes
    (oddPrimeCase : ∀ p : ℕ, p.Prime → Odd p → FermatLastTheoremFor p) : FermatLastTheorem :=
  FermatLastTheorem.of_odd_primes oddPrimeCase

end MathTraverse.FermatExponents
