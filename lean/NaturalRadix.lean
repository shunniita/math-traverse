module

public import NaturalDivision

@[expose] public section

namespace MathTraverse

inductive RadixDigits (base : Natural) : Natural → List Natural → Prop where
  | zero : RadixDigits base .zero []
  | step {n q r : Natural} {digits : List Natural} :
      n ≠ .zero → IsQuotRem n base q r → RadixDigits base q digits →
      RadixDigits base n (r :: digits)

def radixValue (base : Natural) : List Natural → Natural
  | [] => .zero
  | digit :: digits => add (mul base (radixValue base digits)) digit

theorem radix_value_of_digits {base n : Natural} {digits : List Natural}
    (h : RadixDigits base n digits) : radixValue base digits = n := by
  induction h with
  | zero => rfl
  | step _ hdiv _ ih =>
    unfold radixValue
    rw [ih]
    exact hdiv.1

theorem quot_lt_of_base_gt_one {base n q r : Natural} (hb : one < base) (hn : n ≠ .zero)
    (h : IsQuotRem n base q r) : q < n := by
  by_cases hq : q = .zero
  · subst q
    exact ⟨zero_le n, Ne.symm hn⟩
  · have hmul := mul_lt_mul_right hb hq
    rw [one_mul] at hmul
    exact lt_of_lt_of_le hmul ⟨r, h.1⟩

theorem radix_digits_exists (base n : Natural) (hb : one < base) :
    ∃ digits, RadixDigits base n digits := by
  have hb0 : base ≠ .zero := by
    intro he
    have h := hb.1
    rw [he] at h
    exact succ_ne_zero .zero (le_zero h)
  apply strong_induction (fun n => ∃ digits, RadixDigits base n digits) _ n
  intro n ih
  by_cases hn : n = .zero
  · subst n
    exact ⟨[], .zero⟩
  · obtain ⟨q, r, h⟩ := quot_rem_exists n base hb0
    obtain ⟨digits, tail⟩ := ih q (quot_lt_of_base_gt_one hb hn h)
    exact ⟨r :: digits, .step hn h tail⟩

theorem radix_digits_unique {base n : Natural} {ds es : List Natural}
    (left : RadixDigits base n ds) (right : RadixDigits base n es) : ds = es := by
  induction left generalizing es with
  | zero =>
    cases right with
    | zero => rfl
    | step hn => exact False.elim (hn rfl)
  | step hn hdiv _ ih =>
    cases right with
    | zero => exact False.elim (hn rfl)
    | step _ hdiv' tail' =>
      obtain ⟨hq, hr⟩ := quot_rem_unique hdiv hdiv'
      cases hq
      cases hr
      rw [ih tail']

end MathTraverse
