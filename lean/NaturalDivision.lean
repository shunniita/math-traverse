module

public import NaturalArithmetic

@[expose] public section

namespace MathTraverse

theorem exact_quotient_unique {a b x y : Natural} (hb : b ≠ .zero)
    (hx : mul b x = a) (hy : mul b y = a) : x = y := by
  apply mul_right_cancel hb
  rw [mul_comm x b, mul_comm y b, hx, hy]

def IsQuotRem (a b q r : Natural) : Prop := add (mul b q) r = a ∧ r < b

theorem quot_rem_exists (a b : Natural) (hb : b ≠ .zero) :
    ∃ q r, IsQuotRem a b q r := by
  have hz : Natural.zero < b := ⟨zero_le b, Ne.symm hb⟩
  induction a with
  | zero => exact ⟨.zero, .zero, rfl, hz⟩
  | succ a ih =>
    obtain ⟨q, r, he, hr⟩ := ih
    have hstep : add (mul b q) (.succ r) = .succ a := congrArg Natural.succ he
    rcases lt_trichotomy (.succ r) b with ⟨hlt, _⟩ | heq | ⟨_, hnot⟩
    · exact ⟨q, .succ r, hstep, hlt⟩
    · rw [heq] at hstep
      exact ⟨.succ q, .zero, hstep, hz⟩
    · exact False.elim (hnot (succ_le_of_lt hr))

private theorem quot_rem_not_lt {a b q r q' r' : Natural}
    (h : IsQuotRem a b q r) (h' : IsQuotRem a b q' r') : ¬ q < q' := by
  intro hlt
  have hbound : add (mul b q) b ≤ mul b q' := by
    have hm := mul_le_mul_right (succ_le_of_lt hlt) b
    rw [mul_comm _ b, mul_comm q' b] at hm
    exact hm
  have hforward : a < add (mul b q) b := by
    obtain ⟨d, hd⟩ := h.2.1
    refine ⟨⟨d, by rw [← h.1, add_assoc, hd]⟩, ?_⟩
    intro he
    exact h.2.2 (add_left_cancel _ _ (mul b q) (h.1.trans he))
  have hself := lt_of_lt_of_le hforward
    (le_trans hbound (show mul b q' ≤ a from ⟨r', h'.1⟩))
  exact hself.2 rfl

theorem quot_rem_unique {a b q r q' r' : Natural}
    (h : IsQuotRem a b q r) (h' : IsQuotRem a b q' r') : q = q' ∧ r = r' := by
  have hq : q = q' := by
    rcases lt_trichotomy q q' with ⟨hlt, _⟩ | he | ⟨hlt, _⟩
    · exact False.elim (quot_rem_not_lt h h' hlt)
    · exact he
    · exact False.elim (quot_rem_not_lt h' h hlt)
  subst q'
  exact ⟨rfl, add_left_cancel r r' (mul b q) (h.1.trans h'.1.symm)⟩

instance : Dvd Natural where
  dvd a b := ∃ k, mul a k = b

theorem dvd_transitive {a b c : Natural} (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hbc
  exact ⟨mul u v, by rw [← mul_assoc, hu, hv]⟩

theorem dvd_sum {d a b : Natural} (ha : d ∣ a) (hb : d ∣ b) : d ∣ add a b := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  exact ⟨add u v, by rw [mul_add, hu, hv]⟩

theorem dvd_of_dvd_sum {d a r : Natural} (ha : d ∣ a) (hsum : d ∣ add a r) : d ∣ r := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hsum
  by_cases hd : d = .zero
  · subst d
    rw [zero_mul] at hv
    exact ⟨.zero, (add_eq_zero hv.symm).2.symm⟩
  have huv : u ≤ v := by
    rcases le_total u v with h | h
    · exact h
    · by_cases he : v = u
      · exact he ▸ le_refl u
      · have hlt := mul_lt_mul_right (show v < u from ⟨h, he⟩) hd
        rw [mul_comm v d, mul_comm u d, hv, hu] at hlt
        exact False.elim (hlt.2 (le_antisymm hlt.1 ⟨r, rfl⟩))
  obtain ⟨k, hk⟩ := huv
  refine ⟨k, add_left_cancel _ _ a ?_⟩
  rw [← hu, ← mul_add, hk, hv, hu]

theorem common_divisors_remainder {a b q r : Natural} (he : add (mul b q) r = a)
    (d : Natural) : (d ∣ a ∧ d ∣ b) ↔ (d ∣ b ∧ d ∣ r) := by
  constructor
  · intro ⟨ha, hb⟩
    exact ⟨hb, dvd_of_dvd_sum (dvd_transitive hb ⟨q, rfl⟩) (he ▸ ha)⟩
  · intro ⟨hb, hr⟩
    exact ⟨he ▸ dvd_sum (dvd_transitive hb ⟨q, rfl⟩) hr, hb⟩

def IsPositiveCommonMultiple (a b m : Natural) : Prop := m ≠ .zero ∧ a ∣ m ∧ b ∣ m

theorem least_common_multiple_exists {a b : Natural} (ha : a ≠ .zero) (hb : b ≠ .zero) :
    ∃ l, IsPositiveCommonMultiple a b l ∧ ∀ m, IsPositiveCommonMultiple a b m → l ≤ m :=
  exists_least (IsPositiveCommonMultiple a b)
    ⟨mul a b, mul_ne_zero ha hb, ⟨b, rfl⟩, ⟨a, mul_comm b a⟩⟩

theorem least_common_multiple_dvd {a b l m : Natural}
    (hl : IsPositiveCommonMultiple a b l)
    (least : ∀ n, IsPositiveCommonMultiple a b n → l ≤ n)
    (ha : a ∣ m) (hb : b ∣ m) : l ∣ m := by
  obtain ⟨q, r, he, hr⟩ := quot_rem_exists m l hl.1
  have hr0 : r = .zero := by
    by_cases h : r = .zero
    · exact h
    · have hra := dvd_of_dvd_sum (dvd_transitive hl.2.1 ⟨q, rfl⟩) (he ▸ ha)
      have hrb := dvd_of_dvd_sum (dvd_transitive hl.2.2 ⟨q, rfl⟩) (he ▸ hb)
      exact False.elim (hr.2 (le_antisymm hr.1 (least r ⟨h, hra, hrb⟩)))
  rw [hr0] at he
  exact ⟨q, he⟩

end MathTraverse
