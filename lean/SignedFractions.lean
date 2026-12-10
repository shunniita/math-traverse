module

public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MathTraverse

structure SignedFractionRep where
  numerator : ℤ
  denominator : ℕ
  denominator_pos : 0 < denominator

namespace SignedFractionRep

def Same (a b : SignedFractionRep) : Prop :=
  a.numerator * (b.denominator : ℤ) = b.numerator * (a.denominator : ℤ)

def value (a : SignedFractionRep) : ℚ := (a.numerator : ℚ) / (a.denominator : ℚ)

private theorem denominator_ne_zero (a : SignedFractionRep) : (a.denominator : ℚ) ≠ 0 := by
  exact_mod_cast a.denominator_pos.ne'

theorem same_iff_value_eq (a b : SignedFractionRep) : a.Same b ↔ a.value = b.value := by
  unfold Same value
  rw [div_eq_div_iff (denominator_ne_zero a) (denominator_ne_zero b)]
  exact_mod_cast Iff.rfl

instance : Setoid SignedFractionRep where
  r := Same
  iseqv := ⟨fun a => (same_iff_value_eq a a).mpr rfl,
    fun h => (same_iff_value_eq _ _).mpr ((same_iff_value_eq _ _).mp h).symm,
    fun h h' => (same_iff_value_eq _ _).mpr
      (((same_iff_value_eq _ _).mp h).trans ((same_iff_value_eq _ _).mp h'))⟩

def sum (a b : SignedFractionRep) : SignedFractionRep :=
  ⟨a.numerator * b.denominator + b.numerator * a.denominator, a.denominator * b.denominator,
    Nat.mul_pos a.denominator_pos b.denominator_pos⟩

def product (a b : SignedFractionRep) : SignedFractionRep :=
  ⟨a.numerator * b.numerator, a.denominator * b.denominator,
    Nat.mul_pos a.denominator_pos b.denominator_pos⟩

theorem value_sum (a b : SignedFractionRep) : (a.sum b).value = a.value + b.value := by
  simp only [sum, value, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp [denominator_ne_zero a, denominator_ne_zero b]

theorem value_product (a b : SignedFractionRep) : (a.product b).value = a.value * b.value := by
  simp only [product, value, Int.cast_mul, Nat.cast_mul]
  rw [div_mul_div_comm]

end SignedFractionRep

def SignedFraction := Quotient (inferInstance : Setoid SignedFractionRep)

namespace SignedFraction

def ofRep (a : SignedFractionRep) : SignedFraction := Quotient.mk _ a

def ofRat (q : ℚ) : SignedFraction := ofRep ⟨q.num, q.den, q.pos⟩

def value (a : SignedFraction) : ℚ :=
  Quotient.liftOn a SignedFractionRep.value
    (fun _ _ h => (SignedFractionRep.same_iff_value_eq _ _).mp h)

theorem value_ofRat (q : ℚ) : (ofRat q).value = q := by
  change (q.num : ℚ) / (q.den : ℚ) = q
  simpa only [Rat.cast_id] using (Rat.cast_def (K := ℚ) q).symm

theorem value_injective {a b : SignedFraction} (h : a.value = b.value) : a = b := by
  revert h
  exact Quotient.inductionOn₂ a b fun r s h => Quotient.sound
    ((SignedFractionRep.same_iff_value_eq r s).mpr h)

def sum (a b : SignedFraction) : SignedFraction :=
  Quotient.liftOn₂ a b (fun r s => ofRep (r.sum s)) (by
    intro r s r' s' hr hs
    apply Quotient.sound
    apply (SignedFractionRep.same_iff_value_eq _ _).mpr
    rw [SignedFractionRep.value_sum, SignedFractionRep.value_sum,
      (SignedFractionRep.same_iff_value_eq _ _).mp hr, (SignedFractionRep.same_iff_value_eq _ _).mp hs])

def product (a b : SignedFraction) : SignedFraction :=
  Quotient.liftOn₂ a b (fun r s => ofRep (r.product s)) (by
    intro r s r' s' hr hs
    apply Quotient.sound
    apply (SignedFractionRep.same_iff_value_eq _ _).mpr
    rw [SignedFractionRep.value_product, SignedFractionRep.value_product,
      (SignedFractionRep.same_iff_value_eq _ _).mp hr, (SignedFractionRep.same_iff_value_eq _ _).mp hs])

theorem value_sum (a b : SignedFraction) : (a.sum b).value = a.value + b.value :=
  Quotient.inductionOn₂ a b SignedFractionRep.value_sum

theorem value_product (a b : SignedFraction) : (a.product b).value = a.value * b.value :=
  Quotient.inductionOn₂ a b SignedFractionRep.value_product

theorem add_inverse_exists (a : SignedFraction) :
    ∃ b, a.sum b = ofRat 0 := by
  refine ⟨ofRat (-a.value), value_injective ?_⟩
  simp [value_sum, value_ofRat]

theorem product_inverse_exists (a : SignedFraction) (nonzero : a ≠ ofRat 0) :
    ∃ b, a.product b = ofRat 1 := by
  have h : a.value ≠ 0 := by
    intro he
    apply nonzero
    exact value_injective (he.trans (value_ofRat 0).symm)
  refine ⟨ofRat a.value⁻¹, value_injective ?_⟩
  simp [value_product, value_ofRat, h]

end SignedFraction

end MathTraverse
