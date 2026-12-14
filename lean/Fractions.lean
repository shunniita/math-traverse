module

public import NaturalRatio

@[expose] public section

namespace MathTraverse

local infixl:65 " +ₙ " => add
local infixl:70 " *ₙ " => mul

local instance : Std.Associative add := ⟨add_assoc⟩
local instance : Std.Commutative add := ⟨add_comm⟩
local instance : Std.Associative mul := ⟨mul_assoc⟩
local instance : Std.Commutative mul := ⟨mul_comm⟩

structure FractionRep where
  numerator : Natural
  denominator : Natural
  denominator_nonzero : denominator ≠ .zero

namespace FractionRep

def Same (x y : FractionRep) : Prop :=
  x.numerator *ₙ y.denominator = x.denominator *ₙ y.numerator

theorem same_refl (x : FractionRep) : x.Same x := mul_comm _ _

theorem same_symm {x y : FractionRep} (h : x.Same y) : y.Same x := by
  unfold Same at *
  rw [mul_comm y.numerator x.denominator, mul_comm y.denominator x.numerator, h]

theorem same_trans {x y z : FractionRep} (h : x.Same y) (h' : y.Same z) : x.Same z :=
  cross_mul_trans y.denominator_nonzero h h'

instance : Setoid FractionRep where
  r := Same
  iseqv := ⟨same_refl, same_symm, same_trans⟩

def sum (x y : FractionRep) : FractionRep :=
  ⟨x.numerator *ₙ y.denominator +ₙ x.denominator *ₙ y.numerator,
    x.denominator *ₙ y.denominator, mul_ne_zero x.denominator_nonzero y.denominator_nonzero⟩

def product (x y : FractionRep) : FractionRep :=
  ⟨x.numerator *ₙ y.numerator, x.denominator *ₙ y.denominator,
    mul_ne_zero x.denominator_nonzero y.denominator_nonzero⟩

theorem sum_comm (x y : FractionRep) : x.sum y = y.sum x := by
  cases x
  cases y
  simp only [sum, FractionRep.mk.injEq]
  constructor <;> ac_rfl

theorem product_comm (x y : FractionRep) : x.product y = y.product x := by
  cases x
  cases y
  simp only [product, FractionRep.mk.injEq]
  constructor <;> ac_rfl

theorem sum_same_left {x x' : FractionRep} (h : x.Same x') (y : FractionRep) :
    (x.sum y).Same (x'.sum y) := by
  unfold Same at h
  unfold Same sum
  dsimp
  simp only [add_mul, mul_add]
  congr 1
  · calc
      x.numerator *ₙ y.denominator *ₙ (x'.denominator *ₙ y.denominator) =
          (x.numerator *ₙ x'.denominator) *ₙ (y.denominator *ₙ y.denominator) := by ac_rfl
      _ = (x.denominator *ₙ x'.numerator) *ₙ (y.denominator *ₙ y.denominator) := by rw [h]
      _ = (x.denominator *ₙ y.denominator) *ₙ (x'.numerator *ₙ y.denominator) := by ac_rfl
  · ac_rfl

theorem product_same_left {x x' : FractionRep} (h : x.Same x') (y : FractionRep) :
    (x.product y).Same (x'.product y) := by
  unfold Same at h
  calc
    _ = (x.numerator *ₙ x'.denominator) *ₙ (y.numerator *ₙ y.denominator) := by
      unfold product
      dsimp
      ac_rfl
    _ = (x.denominator *ₙ x'.numerator) *ₙ (y.numerator *ₙ y.denominator) := by rw [h]
    _ = _ := by unfold product; dsimp; ac_rfl

theorem reduced_exists (x : FractionRep) : ∃ y, x.Same y ∧ Coprime y.numerator y.denominator := by
  by_cases h : x.numerator = .zero
  · let y : FractionRep := ⟨.zero, one, succ_ne_zero .zero⟩
    refine ⟨y, ?_, fun _ _ hd => eq_one_of_dvd_one hd⟩
    change x.numerator *ₙ one = x.denominator *ₙ .zero
    rw [h, zero_mul]
    rfl
  · let r : Ratio := ⟨x.numerator, x.denominator, h, x.denominator_nonzero⟩
    obtain ⟨s, hs, coprime⟩ := r.reduced_exists
    exact ⟨⟨s.first, s.second, s.second_nonzero⟩, hs, coprime⟩

private theorem zero_numerator_shared {x y : FractionRep}
    (h : x.Same y) (hx : x.numerator = .zero) : y.numerator = .zero := by
  unfold Same at h
  rw [hx, zero_mul] at h
  by_cases hy : y.numerator = .zero
  · exact hy
  · exact False.elim (mul_ne_zero x.denominator_nonzero hy h.symm)

theorem reduced_unique {x y : FractionRep} (h : x.Same y)
    (hx : Coprime x.numerator x.denominator) (hy : Coprime y.numerator y.denominator) :
    x = y := by
  have he : x.numerator = y.numerator ∧ x.denominator = y.denominator := by
    by_cases hx0 : x.numerator = .zero
    · have hy0 := zero_numerator_shared h hx0
      have denOne (z : FractionRep) (hz : z.numerator = .zero)
          (coprime : Coprime z.numerator z.denominator) : z.denominator = one :=
        coprime z.denominator ⟨.zero, hz.symm⟩ ⟨one, mul_one _⟩
      exact ⟨hx0.trans hy0.symm, (denOne x hx0 hx).trans (denOne y hy0 hy).symm⟩
    · have hy0 : y.numerator ≠ .zero := fun hz => hx0 (zero_numerator_shared (same_symm h) hz)
      let a : Ratio := ⟨x.numerator, x.denominator, hx0, x.denominator_nonzero⟩
      let b : Ratio := ⟨y.numerator, y.denominator, hy0, y.denominator_nonzero⟩
      exact Ratio.reduced_unique (x := a) (y := b) h hx hy
  cases x
  cases y
  exact FractionRep.mk.injEq .. ▸ he

def Le (x y : FractionRep) : Prop :=
  x.numerator *ₙ y.denominator ≤ x.denominator *ₙ y.numerator

theorem le_same_left {x x' : FractionRep} (h : x.Same x') (y : FractionRep) :
    x.Le y ↔ x'.Le y := by
  unfold Le Same at *
  have hnum : x.numerator *ₙ y.denominator *ₙ x'.denominator =
      x'.numerator *ₙ y.denominator *ₙ x.denominator := by
    calc
      _ = (x.numerator *ₙ x'.denominator) *ₙ y.denominator := by ac_rfl
      _ = (x.denominator *ₙ x'.numerator) *ₙ y.denominator := by rw [h]
      _ = _ := by ac_rfl
  have hden : x.denominator *ₙ y.numerator *ₙ x'.denominator =
      x'.denominator *ₙ y.numerator *ₙ x.denominator := by ac_rfl
  rw [← mul_le_mul_right_iff _ _ x'.denominator x'.denominator_nonzero,
      hnum, hden, mul_le_mul_right_iff _ _ x.denominator x.denominator_nonzero]

theorem le_same_right {y y' : FractionRep} (h : y.Same y') (x : FractionRep) :
    x.Le y ↔ x.Le y' := by
  unfold Le Same at *
  have hnum : x.numerator *ₙ y.denominator *ₙ y'.denominator =
      x.numerator *ₙ y'.denominator *ₙ y.denominator := by ac_rfl
  have hden : x.denominator *ₙ y.numerator *ₙ y'.denominator =
      x.denominator *ₙ y'.numerator *ₙ y.denominator := by
    calc
      _ = x.denominator *ₙ (y.numerator *ₙ y'.denominator) := by ac_rfl
      _ = x.denominator *ₙ (y.denominator *ₙ y'.numerator) := by rw [h]
      _ = _ := by ac_rfl
  rw [← mul_le_mul_right_iff _ _ y'.denominator y'.denominator_nonzero,
      hnum, hden, mul_le_mul_right_iff _ _ y.denominator y.denominator_nonzero]

end FractionRep

def Fraction := Quotient (inferInstance : Setoid FractionRep)

namespace Fraction

def ofRep (x : FractionRep) : Fraction := Quotient.mk _ x

def ofNatural (n : Natural) : Fraction :=
  ofRep ⟨n, one, succ_ne_zero .zero⟩

def sum (x y : Fraction) : Fraction :=
  Quotient.liftOn₂ x y (fun a b => ofRep (a.sum b)) (by
    intro a b a' b' ha hb
    apply Quotient.sound
    apply FractionRep.same_trans (FractionRep.sum_same_left ha b)
    rw [FractionRep.sum_comm a' b, FractionRep.sum_comm a' b']
    exact FractionRep.sum_same_left hb a')

def product (x y : Fraction) : Fraction :=
  Quotient.liftOn₂ x y (fun a b => ofRep (a.product b)) (by
    intro a b a' b' ha hb
    apply Quotient.sound
    apply FractionRep.same_trans (FractionRep.product_same_left ha b)
    rw [FractionRep.product_comm a' b, FractionRep.product_comm a' b']
    exact FractionRep.product_same_left hb a')

instance : LE Fraction where
  le x y := Quotient.liftOn₂ x y FractionRep.Le (by
    intro a b a' b' ha hb
    exact propext ((FractionRep.le_same_left ha b).trans (FractionRep.le_same_right hb a')))

instance : LT Fraction where
  lt x y := x ≤ y ∧ ¬ y ≤ x

theorem ofNatural_le_iff (a b : Natural) : ofNatural a ≤ ofNatural b ↔ a ≤ b := by
  change a *ₙ one ≤ one *ₙ b ↔ a ≤ b
  rw [mul_one, one_mul]

theorem ofNatural_injective {a b : Natural} (h : ofNatural a = ofNatural b) : a = b := by
  have he : a *ₙ one = one *ₙ b := Quotient.exact h
  rw [mul_one, one_mul] at he
  exact he

theorem ofNatural_add (a b : Natural) : ofNatural (a +ₙ b) = (ofNatural a).sum (ofNatural b) := by
  apply Quotient.sound
  change (a +ₙ b) *ₙ (one *ₙ one) = one *ₙ (a *ₙ one +ₙ one *ₙ b)
  simp only [mul_one, one_mul]

theorem ofNatural_mul (a b : Natural) : ofNatural (a *ₙ b) = (ofNatural a).product (ofNatural b) := by
  apply Quotient.sound
  change a *ₙ b *ₙ (one *ₙ one) = one *ₙ (a *ₙ b)
  simp only [mul_one, one_mul]

theorem sum_comm (x y : Fraction) : x.sum y = y.sum x :=
  Quotient.inductionOn₂ x y fun a b => congrArg ofRep (FractionRep.sum_comm a b)

theorem product_comm (x y : Fraction) : x.product y = y.product x :=
  Quotient.inductionOn₂ x y fun a b => congrArg ofRep (FractionRep.product_comm a b)

theorem sum_assoc (x y z : Fraction) : (x.sum y).sum z = x.sum (y.sum z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound ?_)
  change ((a.sum b).sum c).Same (a.sum (b.sum c))
  simp only [FractionRep.Same, FractionRep.sum, add_mul, mul_add]
  ac_rfl

theorem product_assoc (x y z : Fraction) : (x.product y).product z = x.product (y.product z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound ?_)
  change ((a.product b).product c).Same (a.product (b.product c))
  simp only [FractionRep.Same, FractionRep.product]
  ac_rfl

theorem product_sum (x y z : Fraction) : x.product (y.sum z) = (x.product y).sum (x.product z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound ?_)
  change (a.product (b.sum c)).Same ((a.product b).sum (a.product c))
  simp only [FractionRep.Same, FractionRep.sum, FractionRep.product, add_mul, mul_add]
  ac_rfl

theorem sum_zero (x : Fraction) : x.sum (ofNatural .zero) = x := by
  refine Quotient.inductionOn x (fun a => Quotient.sound ?_)
  change (a.numerator *ₙ one +ₙ a.denominator *ₙ .zero) *ₙ a.denominator =
    (a.denominator *ₙ one) *ₙ a.numerator
  rw [mul_one, mul_one]
  exact mul_comm a.numerator a.denominator

theorem product_one (x : Fraction) : x.product (ofNatural one) = x := by
  refine Quotient.inductionOn x (fun a => Quotient.sound ?_)
  change a.numerator *ₙ one *ₙ a.denominator = (a.denominator *ₙ one) *ₙ a.numerator
  rw [mul_one, mul_one, mul_comm]

theorem product_reciprocal (x : FractionRep) (h : x.numerator ≠ .zero) :
    (ofRep x).product (ofRep ⟨x.denominator, x.numerator, h⟩) = ofNatural one := by
  apply Quotient.sound
  change x.numerator *ₙ x.denominator *ₙ one = (x.denominator *ₙ x.numerator) *ₙ one
  ac_rfl

theorem exists_fraction_between {x y : Fraction} (h : x < y) : ∃ z, x < z ∧ z < y := by
  revert h
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  let den := a.denominator *ₙ b.denominator
  let p := a.numerator *ₙ b.denominator
  let q := a.denominator *ₙ b.numerator
  have hden : den ≠ .zero := mul_ne_zero a.denominator_nonzero b.denominator_nonzero
  have htwo : two ≠ .zero := succ_ne_zero one
  have hlt : p < q := by
    have he : p ≤ q ∧ ¬ q ≤ p := by
      change (p ≤ q ∧ ¬ b.numerator *ₙ a.denominator ≤ b.denominator *ₙ a.numerator) at h
      rw [mul_comm b.numerator a.denominator, mul_comm b.denominator a.numerator] at h
      exact h
    exact ⟨he.1, fun e => he.2 (e ▸ le_refl p)⟩
  let a' : FractionRep := ⟨p, den, hden⟩
  let b' : FractionRep := ⟨q, den, hden⟩
  let mid : FractionRep := ⟨p +ₙ q, two *ₙ den, mul_ne_zero htwo hden⟩
  have ea : a.Same a' := by
    change a.numerator *ₙ den = a.denominator *ₙ p
    dsimp only [den, p]
    ac_rfl
  have eb : b.Same b' := by
    change b.numerator *ₙ den = b.denominator *ₙ q
    dsimp only [den, q]
    ac_rfl
  have ha : ofRep a = ofRep a' := Quotient.sound ea
  have hb : ofRep b = ofRep b' := Quotient.sound eb
  refine ⟨ofRep mid, ?_⟩
  change ofRep a < ofRep mid ∧ ofRep mid < ofRep b
  rw [ha, hb]
  have two_mul (n : Natural) : two *ₙ n = n +ₙ n := by
    change mul (.succ one) n = _
    rw [succ_mul, one_mul]
  have lower : (p +ₙ p) < p +ₙ q := by
    have h₁ := (add_le_add_right_iff p q p).mpr hlt.1
    rw [add_comm q p] at h₁
    exact ⟨h₁, fun he => hlt.2 (add_left_cancel _ _ p he)⟩
  have upper : p +ₙ q < q +ₙ q :=
    ⟨(add_le_add_right_iff p q q).mpr hlt.1, fun he => hlt.2 (add_right_cancel _ _ q he)⟩
  have lower' := mul_lt_mul_right lower hden
  have upper' := mul_lt_mul_right upper hden
  have hleft : p *ₙ (two *ₙ den) = (p +ₙ p) *ₙ den := by
    rw [← mul_assoc, mul_comm p two, two_mul]
  have hright : (two *ₙ den) *ₙ q = (q +ₙ q) *ₙ den := by
    rw [mul_comm _ q, ← mul_assoc, mul_comm q two, two_mul]
  change (p *ₙ (two *ₙ den) ≤ den *ₙ (p +ₙ q) ∧
      ¬ (p +ₙ q) *ₙ den ≤ (two *ₙ den) *ₙ p) ∧
    ((p +ₙ q) *ₙ den ≤ (two *ₙ den) *ₙ q ∧
      ¬ q *ₙ (two *ₙ den) ≤ den *ₙ (p +ₙ q))
  rw [mul_comm den (p +ₙ q), mul_comm (two *ₙ den) p, mul_comm q (two *ₙ den),
      hleft, hright]
  exact ⟨⟨lower'.1, fun hn => lower'.2 (le_antisymm lower'.1 hn)⟩,
    ⟨upper'.1, fun hn => upper'.2 (le_antisymm upper'.1 hn)⟩⟩

end Fraction

end MathTraverse
