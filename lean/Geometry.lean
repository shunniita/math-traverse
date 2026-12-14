module

public import Lean

@[expose] public section

namespace MathTraverse

open Std Lean.Grind

theorem equal_supplementary {R : Type} [Field R] [IsCharP R 0]
    (x y : R) (hsum : x + y = 180) (heq : x = y) :
    x = 90 ∧ y = 90 := by
  grind

private theorem square_from_ratio {R : Type} [Field R] (x c p : R)
    (hx : x ≠ 0) (hc : c ≠ 0) (ratio : x / c = p / x) :
    x ^ 2 = c * p := by
  calc
    x ^ 2 = (x / c * c) * x := by rw [Field.div_mul_cancel hc]; grind
    _ = (p / x * c) * x := by rw [ratio]
    _ = c * (p / x * x) := by grind
    _ = c * p := by rw [Field.div_mul_cancel hx]

theorem pythagoras_from_similarity {R : Type} [Field R]
    (a b c p q : R)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ratioB : b / c = p / b) (ratioA : a / c = q / a) (hseg : p + q = c) :
    a ^ 2 + b ^ 2 = c ^ 2 := by
  calc
    a ^ 2 + b ^ 2 = c * q + c * p := by
      rw [square_from_ratio a c q ha hc ratioA, square_from_ratio b c p hb hc ratioB]
    _ = c * (p + q) := by grind
    _ = c ^ 2 := by grind

theorem pythagoras_from_aa {P R : Type} [Field R]
    (length : P → P → R) (angle : P → P → P → R)
    (triangle : P → P → P → Prop) (between : P → P → P → Prop)
    (length_symm : ∀ a b, length a b = length b a)
    (angle_symm : ∀ a o b, angle a o b = angle b o a)
    (segment_add : ∀ {a h b}, between a h b → length a h + length h b = length a b)
    (angles_of_segment : ∀ {a h b c}, between a h b →
      angle c a b = angle h a c ∧ angle c b a = angle h b c)
    (aa : ∀ {a b c a' b' c'}, triangle a b c → triangle a' b' c' →
      angle b a c = angle b' a' c' → angle a b c = angle a' b' c' →
      length a' b' / length a b = length a' c' / length a c)
    {a b c : P}
    (mainA : triangle a c b) (mainB : triangle b c a) (rightC : angle a c b = 90)
    (ha : length b c ≠ 0) (hb : length a c ≠ 0) (hc : length a b ≠ 0)
    (altitude : ∃ h, between a h b ∧ triangle a h c ∧ triangle b h c ∧
      angle a h c = 90 ∧ angle b h c = 90) :
    length b c ^ 2 + length a c ^ 2 = length a b ^ 2 := by
  obtain ⟨h, hbetween, footA, footB, rightA, rightB⟩ := altitude
  obtain ⟨sharedA, sharedB⟩ := angles_of_segment (c := c) hbetween
  have rightC' : angle b c a = 90 := (angle_symm b c a).trans rightC
  have ratioB := (aa mainA footA sharedA (rightC.trans rightA.symm)).symm
  have ratioA := (aa mainB footB sharedB (rightC'.trans rightB.symm)).symm
  rw [length_symm b a, length_symm b h] at ratioA
  exact pythagoras_from_similarity (length b c) (length a c) (length a b)
    (length a h) (length h b) ha hb hc ratioB ratioA (segment_add hbetween)

theorem pythagoras_from_area {R : Type} [Field R] (a b c : R) (h₂ : (2 : R) ≠ 0)
    (partition : (a + b) ^ 2 = 4 * (a * b / 2) + c ^ 2) :
    a ^ 2 + b ^ 2 = c ^ 2 := by
  have htriangle : a * b / 2 * 2 = a * b := Field.div_mul_cancel h₂
  have hfour : 4 * (a * b / 2) = 2 * (a * b) := by grind
  rw [hfour] at partition
  grind

theorem ratio_eq_of_order_and_dense_agreement {R : Type} [LE R] [LT R]
    [IsLinearOrder R] [LawfulOrderLT R] (mapped : R → R) (inside dense : R → Prop)
    (order : ∀ ⦃x y⦄, inside x → inside y → x < y → mapped x ≤ mapped y)
    (between : ∀ ⦃x y⦄, inside x → inside y → x < y →
      ∃ t, inside t ∧ dense t ∧ x < t ∧ t < y)
    (agreement : ∀ ⦃t⦄, inside t → dense t → mapped t = t)
    {r : R} (hr : inside r) (hs : inside (mapped r)) : mapped r = r := by
  rcases LinearOrder.trichotomy (mapped r) r with hlt | he | hgt
  · obtain ⟨t, ht, hd, hst, htr⟩ := between hs hr hlt
    have h := order ht hr htr
    rw [agreement ht hd] at h
    exact False.elim ((Preorder.not_ge_of_lt hst) h)
  · exact he
  · obtain ⟨t, ht, hd, hrt, hts⟩ := between hr hs hgt
    have h := order hr ht hrt
    rw [agreement ht hd] at h
    exact False.elim ((Preorder.not_ge_of_lt hts) h)

end MathTraverse
