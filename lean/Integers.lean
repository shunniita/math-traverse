module

public import Lean
public import NaturalArithmetic

@[expose] public section

namespace MathTraverse

def Natural.toNat : Natural → Nat
  | .zero => 0
  | .succ n => n.toNat + 1

def Natural.ofNat : Nat → Natural
  | 0 => .zero
  | n + 1 => .succ (Natural.ofNat n)

theorem Natural.toNat_ofNat (n : Nat) : (Natural.ofNat n).toNat = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

theorem Natural.ofNat_toNat (n : Natural) : Natural.ofNat n.toNat = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Natural.succ ih

theorem Natural.toNat_injective {a b : Natural} (h : a.toNat = b.toNat) : a = b := by
  have he := congrArg Natural.ofNat h
  rwa [ofNat_toNat, ofNat_toNat] at he

theorem Natural.toNat_add (a b : Natural) : (add a b).toNat = a.toNat + b.toNat := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (· + 1) ih

theorem Natural.toNat_mul (a b : Natural) : (mul a b).toNat = a.toNat * b.toNat := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (add (mul a b) a).toNat = a.toNat * (b.toNat + 1)
    rw [toNat_add, ih, Nat.mul_add, Nat.mul_one]

theorem Natural.toNat_le_iff (a b : Natural) : a.toNat ≤ b.toNat ↔ a ≤ b := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    refine ⟨Natural.ofNat d, Natural.toNat_injective ?_⟩
    rw [toNat_add, toNat_ofNat, ← hd]
  · intro ⟨d, hd⟩
    have h := congrArg Natural.toNat hd
    rw [toNat_add] at h
    omega

structure DifferenceRep where
  positive : Natural
  negative : Natural

namespace DifferenceRep

def Same (x y : DifferenceRep) : Prop := add x.positive y.negative = add x.negative y.positive

def value (x : DifferenceRep) : Int := (x.positive.toNat : Int) - (x.negative.toNat : Int)

theorem same_iff_value_eq (x y : DifferenceRep) : x.Same y ↔ x.value = y.value := by
  have h (a b : Natural) : a = b ↔ a.toNat = b.toNat :=
    ⟨fun he => congrArg Natural.toNat he, Natural.toNat_injective⟩
  unfold Same value
  rw [h, Natural.toNat_add, Natural.toNat_add]
  omega

instance : Setoid DifferenceRep where
  r := Same
  iseqv :=
    ⟨fun x => (same_iff_value_eq x x).mpr rfl,
      fun h => (same_iff_value_eq _ _).mpr ((same_iff_value_eq _ _).mp h).symm,
      fun h h' => (same_iff_value_eq _ _).mpr
        (((same_iff_value_eq _ _).mp h).trans ((same_iff_value_eq _ _).mp h'))⟩

def sum (x y : DifferenceRep) : DifferenceRep :=
  ⟨add x.positive y.positive, add x.negative y.negative⟩

def negativeOf (x : DifferenceRep) : DifferenceRep := ⟨x.negative, x.positive⟩

def product (x y : DifferenceRep) : DifferenceRep :=
  ⟨add (mul x.positive y.positive) (mul x.negative y.negative),
    add (mul x.positive y.negative) (mul x.negative y.positive)⟩

theorem value_sum (x y : DifferenceRep) : (x.sum y).value = x.value + y.value := by
  simp only [sum, value, Natural.toNat_add, Int.natCast_add]
  omega

theorem value_negativeOf (x : DifferenceRep) : x.negativeOf.value = -x.value := by
  unfold negativeOf value
  dsimp
  omega

theorem value_product (x y : DifferenceRep) : (x.product y).value = x.value * y.value := by
  simp only [product, value, Natural.toNat_add, Natural.toNat_mul, Int.natCast_add, Int.natCast_mul]
  grind

end DifferenceRep

def Integer := Quotient (inferInstance : Setoid DifferenceRep)

namespace Integer

def ofRep (x : DifferenceRep) : Integer := Quotient.mk _ x

def ofNatural (n : Natural) : Integer := ofRep ⟨n, .zero⟩

def value (x : Integer) : Int :=
  Quotient.liftOn x DifferenceRep.value fun _ _ h => (DifferenceRep.same_iff_value_eq _ _).mp h

instance : LE Integer where
  le x y := x.value ≤ y.value

instance : LT Integer where
  lt x y := x.value < y.value

theorem ofRep_le_iff (a b : DifferenceRep) :
    ofRep a ≤ ofRep b ↔ add a.positive b.negative ≤ add a.negative b.positive := by
  change a.value ≤ b.value ↔ _
  rw [← Natural.toNat_le_iff, Natural.toNat_add, Natural.toNat_add]
  unfold DifferenceRep.value
  omega

theorem value_injective {x y : Integer} (h : x.value = y.value) : x = y := by
  revert h
  exact Quotient.inductionOn₂ x y fun a b h =>
    Quotient.sound ((DifferenceRep.same_iff_value_eq a b).mpr h)

theorem value_surjective (z : Int) : ∃ x : Integer, x.value = z := by
  cases z with
  | ofNat n =>
    refine ⟨ofNatural (Natural.ofNat n), ?_⟩
    change ((Natural.ofNat n).toNat : Int) - 0 = (n : Int)
    rw [Natural.toNat_ofNat, Int.sub_zero]
  | negSucc n =>
    refine ⟨ofRep ⟨.zero, Natural.ofNat (n + 1)⟩, ?_⟩
    change 0 - ((Natural.ofNat (n + 1)).toNat : Int) = Int.negSucc n
    rw [Natural.toNat_ofNat]
    omega

def sum (x y : Integer) : Integer :=
  Quotient.liftOn₂ x y (fun a b => ofRep (a.sum b)) (by
    intro a b a' b' ha hb
    apply Quotient.sound
    apply (DifferenceRep.same_iff_value_eq _ _).mpr
    rw [DifferenceRep.value_sum, DifferenceRep.value_sum,
      (DifferenceRep.same_iff_value_eq a a').mp ha, (DifferenceRep.same_iff_value_eq b b').mp hb])

def negativeOf (x : Integer) : Integer :=
  Quotient.liftOn x (fun a => ofRep a.negativeOf) (by
    intro a b h
    apply Quotient.sound
    apply (DifferenceRep.same_iff_value_eq _ _).mpr
    rw [DifferenceRep.value_negativeOf, DifferenceRep.value_negativeOf,
      (DifferenceRep.same_iff_value_eq a b).mp h])

def product (x y : Integer) : Integer :=
  Quotient.liftOn₂ x y (fun a b => ofRep (a.product b)) (by
    intro a b a' b' ha hb
    apply Quotient.sound
    apply (DifferenceRep.same_iff_value_eq _ _).mpr
    rw [DifferenceRep.value_product, DifferenceRep.value_product,
      (DifferenceRep.same_iff_value_eq a a').mp ha, (DifferenceRep.same_iff_value_eq b b').mp hb])

@[simp] theorem value_sum (x y : Integer) : (x.sum y).value = x.value + y.value :=
  Quotient.inductionOn₂ x y DifferenceRep.value_sum

@[simp] theorem value_negativeOf (x : Integer) : x.negativeOf.value = -x.value :=
  Quotient.inductionOn x DifferenceRep.value_negativeOf

@[simp] theorem value_product (x y : Integer) : (x.product y).value = x.value * y.value :=
  Quotient.inductionOn₂ x y DifferenceRep.value_product

@[simp] theorem value_ofNatural (n : Natural) : (ofNatural n).value = (n.toNat : Int) :=
  Int.sub_zero _

theorem sum_comm (x y : Integer) : x.sum y = y.sum x := by
  apply value_injective
  simp only [value_sum, Int.add_comm]

theorem sum_assoc (x y z : Integer) : (x.sum y).sum z = x.sum (y.sum z) := by
  apply value_injective
  simp only [value_sum, Int.add_assoc]

theorem sum_zero (x : Integer) : x.sum (ofNatural .zero) = x := by
  apply value_injective
  simp [Natural.toNat]

theorem sum_negativeOf (x : Integer) : x.sum x.negativeOf = ofNatural .zero := by
  apply value_injective
  simp [Natural.toNat]
  omega

theorem difference_unique (x y : Integer) :
    ∃ z, y.sum z = x ∧ ∀ w, y.sum w = x → w = z := by
  refine ⟨x.sum y.negativeOf, ?_, ?_⟩
  · apply value_injective
    simp only [value_sum, value_negativeOf]
    omega
  · intro w he
    apply value_injective
    have h := congrArg value he
    simp only [value_sum, value_negativeOf] at h ⊢
    omega

theorem product_comm (x y : Integer) : x.product y = y.product x := by
  apply value_injective
  simp only [value_product, Int.mul_comm]

theorem product_assoc (x y z : Integer) : (x.product y).product z = x.product (y.product z) := by
  apply value_injective
  simp only [value_product, Int.mul_assoc]

theorem product_sum (x y z : Integer) : x.product (y.sum z) = (x.product y).sum (x.product z) := by
  apply value_injective
  simp only [value_product, value_sum, Int.mul_add]

theorem product_one (x : Integer) : x.product (ofNatural one) = x := by
  apply value_injective
  simp [one, Natural.toNat]

theorem negative_product (x y : Integer) : x.negativeOf.product y = (x.product y).negativeOf := by
  apply value_injective
  simp
  grind

theorem negative_product_negative (x y : Integer) :
    x.negativeOf.product y.negativeOf = x.product y := by
  apply value_injective
  simp
  grind

def IsQuotRem (a b q r : Integer) : Prop :=
  (b.product q).sum r = a ∧ ofNatural .zero ≤ r ∧ r < b

theorem quot_rem_exists (a b : Integer) (positive : ofNatural .zero < b) :
    ∃ q r, IsQuotRem a b q r := by
  have hb : 0 < b.value := positive
  obtain ⟨q, hq⟩ := value_surjective (a.value / b.value)
  obtain ⟨r, hr⟩ := value_surjective (a.value % b.value)
  refine ⟨q, r, ?_, ?_, ?_⟩
  · apply value_injective
    rw [value_sum, value_product, hq, hr, Int.mul_ediv_add_emod]
  · change 0 ≤ r.value
    rw [hr]
    exact Int.emod_nonneg _ (Int.ne_of_gt hb)
  · change r.value < b.value
    rw [hr]
    exact Int.emod_lt_of_pos _ hb

theorem quot_rem_unique {a b q r q' r' : Integer} (positive : ofNatural .zero < b)
    (h : IsQuotRem a b q r) (h' : IsQuotRem a b q' r') : q = q' ∧ r = r' := by
  have hb : 0 < b.value := positive
  have normalize {x y : Integer} (hy : IsQuotRem a b x y) :
      a.value / b.value = x.value ∧ a.value % b.value = y.value := by
    apply (Int.ediv_emod_unique hb).mpr
    have he := congrArg value hy.1
    rw [value_sum, value_product, Int.add_comm] at he
    exact ⟨he, hy.2.1, hy.2.2⟩
  obtain ⟨hq, hr⟩ := normalize h
  obtain ⟨hq', hr'⟩ := normalize h'
  exact ⟨value_injective (hq.symm.trans hq'), value_injective (hr.symm.trans hr')⟩

end Integer

end MathTraverse
