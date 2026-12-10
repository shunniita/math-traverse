module

public import Fractions
public import Integers

@[expose] public section

namespace MathTraverse

private theorem even_of_even_square (n : Nat) (h : n * n % 2 = 0) : n % 2 = 0 := by
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases he : n % 2 = 0
  · exact he
  · have ho : n % 2 = 1 := by omega
    rw [Nat.mul_mod, ho] at h
    omega

private theorem two_dvd_of_even_toNat {n : Natural} (h : n.toNat % 2 = 0) : two ∣ n := by
  refine ⟨Natural.ofNat (n.toNat / 2), Natural.toNat_injective ?_⟩
  rw [Natural.toNat_mul, Natural.toNat_ofNat]
  change 2 * (n.toNat / 2) = n.toNat
  have he := Nat.div_add_mod n.toNat 2
  omega

theorem fraction_square_ne_two (x : Fraction) : x.product x ≠ Fraction.ofNatural two := by
  refine Quotient.inductionOn x ?_
  intro r h
  obtain ⟨s, hrs, coprime⟩ := r.reduced_exists
  have he : Fraction.ofRep r = Fraction.ofRep s := Quotient.sound hrs
  change (Fraction.ofRep r).product (Fraction.ofRep r) = Fraction.ofNatural two at h
  rw [he] at h
  have hs : mul (mul s.numerator s.numerator) one =
      mul (mul s.denominator s.denominator) two := Quotient.exact h
  rw [mul_one] at hs
  have hnat := congrArg Natural.toNat hs
  simp only [Natural.toNat_mul] at hnat
  let p := s.numerator.toNat
  let q := s.denominator.toNat
  change p * p = q * q * 2 at hnat
  have hp : p % 2 = 0 := even_of_even_square p (by rw [hnat]; omega)
  have half : p = 2 * (p / 2) := by
    have h := Nat.div_add_mod p 2
    omega
  have hq2 : q * q = (p / 2) * (p / 2) * 2 := by
    have he' : p * p = 4 * ((p / 2) * (p / 2)) := by rw [half]; grind
    omega
  have hq : q % 2 = 0 := even_of_even_square q (by rw [hq2]; omega)
  exact succ_ne_self one (coprime two (two_dvd_of_even_toNat hp) (two_dvd_of_even_toNat hq))

theorem integer_ratio_square_ne_two (p q : Int) (hq : q ≠ 0) :
    p * p ≠ 2 * (q * q) := by
  intro he
  let a := Natural.ofNat p.natAbs
  let b := Natural.ofNat q.natAbs
  have hb : b ≠ .zero := by
    intro hz
    have h := congrArg Natural.toNat hz
    change (Natural.ofNat q.natAbs).toNat = 0 at h
    rw [Natural.toNat_ofNat] at h
    exact hq (Int.natAbs_eq_zero.mp h)
  let x := Fraction.ofRep ⟨a, b, hb⟩
  apply fraction_square_ne_two x
  apply Quotient.sound
  change mul (mul a a) one = mul (mul b b) two
  apply Natural.toNat_injective
  rw [mul_one]
  simp only [Natural.toNat_mul, a, b, Natural.toNat_ofNat]
  change p.natAbs * p.natAbs = q.natAbs * q.natAbs * 2
  have h := congrArg Int.natAbs he
  simp only [Int.natAbs_mul] at h
  exact h.trans (Nat.mul_comm 2 _)

end MathTraverse
