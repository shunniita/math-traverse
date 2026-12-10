module

public import DecimalReals

@[expose] public section
namespace MathTraverse.DecimalReals

open Set

def Decimal.PrefixLE (d e : Decimal) : Prop := ∀ n, d.prefix n ≤ e.prefix n

theorem Decimal.prefix_succ_div (d : Decimal) (n : ℕ) : d.prefix (n + 1) / 10 = d.prefix n := by
  have digit := (d.digit n).isLt
  change (10 * d.prefix n + (d.digit n).val) / 10 = d.prefix n
  omega

private theorem earlier_prefix_eq {d e : Decimal} {n i : ℕ} (hi : i ≤ n) (equal : d.prefix n = e.prefix n) :
    d.prefix i = e.prefix i := by
  induction n with
  | zero => simpa [show i = 0 by omega] using equal
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact equal
    · apply ih (Nat.le_of_lt_succ hi)
      rw [← d.prefix_succ_div n, ← e.prefix_succ_div n, equal]

theorem Decimal.prefix_lt_iff_lexLess {d e : Decimal} : (∃ n, d.prefix n < e.prefix n) ↔ d.LexLess e := by
  constructor
  · rintro ⟨n, smaller⟩
    induction n with
    | zero => exact Or.inl smaller
    | succ n ih =>
      rcases lt_trichotomy (d.prefix n) (e.prefix n) with less | equal | greater
      · exact ih less
      · have previous (i : ℕ) (hi : i ≤ n) : d.prefix i = e.prefix i := earlier_prefix_eq hi equal
        right
        refine ⟨previous 0 (Nat.zero_le _), n, fun i hi => Fin.ext ?_, ?_⟩
        · have step := previous (i + 1) (Nat.succ_le_of_lt hi)
          rw [Decimal.prefix, Decimal.prefix, previous i hi.le] at step
          exact Nat.add_left_cancel step
        · rw [Decimal.prefix, Decimal.prefix, equal] at smaller
          exact Nat.lt_of_add_lt_add_left smaller
      · have dDigit := (d.digit n).isLt
        change 10 * d.prefix n + (d.digit n).val < 10 * e.prefix n + (e.digit n).val at smaller
        have eDigit := (e.digit n).isLt
        omega
  · rintro (whole | ⟨whole, i, initial, digit⟩)
    · exact ⟨0, whole⟩
    · have equal := Decimal.prefix_eq_of_digits_eq whole i initial
      exact ⟨i + 1, by simpa only [Decimal.prefix, equal] using Nat.add_lt_add_left digit (10 * e.prefix i)⟩

theorem Decimal.prefixLE_iff_not_lexLess {d e : Decimal} : d.PrefixLE e ↔ ¬ e.LexLess d := by
  simp only [Decimal.PrefixLE, ← Decimal.prefix_lt_iff_lexLess, not_exists, not_lt]

theorem Decimal.prefixLE_iff_value_le {d e : Decimal} (hd : d.Canonical) (he : e.Canonical) :
    d.PrefixLE e ↔ d.value ≤ e.value := by
  rw [Decimal.prefixLE_iff_not_lexLess, Decimal.lexLess_iff_value_lt he hd, not_lt]

def Decimal.ofPrefixes (p : ℕ → ℕ) : Decimal where
  whole := p 0
  digit n := ⟨p (n + 1) % 10, Nat.mod_lt _ (by decide)⟩

theorem Decimal.ofPrefixes_prefix (p : ℕ → ℕ) (compatible : ∀ n, p (n + 1) / 10 = p n) (n : ℕ) :
    (ofPrefixes p).prefix n = p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 10 * (ofPrefixes p).prefix n + p (n + 1) % 10 = p (n + 1)
    rw [ih, ← compatible n, Nat.div_add_mod]

private theorem extrema_compatible {A : Set Decimal} (p : ℕ → ℕ) (order : ℕ → ℕ → Prop)
    (extremal : ∀ n d, d ∈ A → order (p n) (d.prefix n))
    (attained : ∀ n, ∃ d ∈ A, d.prefix n = p n)
    (antisymmetric : ∀ {a b}, order a b → order b a → a = b)
    (divide : ∀ {a b}, order a b → order (a / 10) (b / 10)) :
    ∀ n, p (n + 1) / 10 = p n := by
  intro n
  obtain ⟨d, inA, next⟩ := attained (n + 1)
  obtain ⟨e, einA, current⟩ := attained n
  apply antisymmetric
  · have compare := divide (extremal (n + 1) e einA)
    rwa [e.prefix_succ_div, current] at compare
  · rw [← next, d.prefix_succ_div]
    exact extremal n d inA

theorem Decimal.exists_greatest_prefixes {A : Set Decimal} (nonempty : A.Nonempty) {bound : Decimal}
    (bounded : ∀ d ∈ A, d.PrefixLE bound) :
    ∃ s : Decimal, (∀ d ∈ A, d.PrefixLE s) ∧ (∀ n, ∃ d ∈ A, d.prefix n = s.prefix n) := by
  let p (n : ℕ) := sSup ((fun d : Decimal => d.prefix n) '' A)
  have boundedAt (n : ℕ) : BddAbove ((fun d : Decimal => d.prefix n) '' A) :=
    ⟨bound.prefix n, fun _ ⟨d, inA, eq⟩ => eq ▸ bounded d inA n⟩
  have attained (n : ℕ) : ∃ d ∈ A, d.prefix n = p n :=
    Nat.sSup_mem (nonempty.image _) (boundedAt n)
  have extremal (n : ℕ) (d : Decimal) (inA : d ∈ A) : d.prefix n ≤ p n :=
    le_csSup (boundedAt n) (mem_image_of_mem _ inA)
  have compatible := extrema_compatible p (· ≥ ·) extremal attained (fun ab ba => le_antisymm ba ab)
    (fun h => Nat.div_le_div_right h)
  refine ⟨ofPrefixes p, ?_, ?_⟩
  · intro d inA n
    rw [ofPrefixes_prefix p compatible]
    exact extremal n d inA
  · intro n
    rw [ofPrefixes_prefix p compatible]
    exact attained n

theorem Decimal.exists_least_prefixes {A : Set Decimal} (nonempty : A.Nonempty) :
    ∃ s : Decimal, (∀ d ∈ A, s.PrefixLE d) ∧ (∀ n, ∃ d ∈ A, d.prefix n = s.prefix n) := by
  let p (n : ℕ) := sInf ((fun d : Decimal => d.prefix n) '' A)
  have attained (n : ℕ) : ∃ d ∈ A, d.prefix n = p n := Nat.sInf_mem (nonempty.image _)
  have extremal (n : ℕ) (d : Decimal) (inA : d ∈ A) : p n ≤ d.prefix n :=
    csInf_le (OrderBot.bddBelow _) (mem_image_of_mem _ inA)
  have compatible := extrema_compatible p (· ≤ ·) extremal attained le_antisymm (fun h => Nat.div_le_div_right h)
  refine ⟨ofPrefixes p, ?_, ?_⟩
  · intro d inA n
    rw [ofPrefixes_prefix p compatible]
    exact extremal n d inA
  · intro n
    rw [ofPrefixes_prefix p compatible]
    exact attained n

private theorem carry_prefixes_compatible (d : Decimal) (start : ℕ)
    (canCarry : ∀ n, n + 1 = start → (d.digit n).val < 9) :
    ∀ n, (if n + 1 < start then d.prefix (n + 1) else (d.prefix start + 1) * 10 ^ (n + 1 - start)) / 10 =
      (if n < start then d.prefix n else (d.prefix start + 1) * 10 ^ (n - start)) := by
  intro n
  rcases lt_trichotomy (n + 1) start with earlier | atStart | later
  · rw [ite_eq_left earlier, ite_eq_left (by omega), d.prefix_succ_div]
  · rw [ite_eq_right atStart.not_lt, ite_eq_left (by omega), ← atStart, Nat.sub_self, pow_zero, mul_one, Decimal.prefix]
    have digit := canCarry n atStart
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), show n + 1 - start = (n - start) + 1 by omega, pow_succ,
      ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 10)]

private theorem prefix_succ_add_one_mul_pow (d : Decimal) {start : ℕ}
    (nines : ∀ n ≥ start, (d.digit n).val = 9) (k : ℕ) :
    d.prefix (start + k) + 1 = (d.prefix start + 1) * 10 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Decimal.prefix, nines _ (Nat.le_add_right start k), pow_succ, ← Nat.mul_assoc, ← ih]
    omega

private theorem prefix_mul_pow_le (d : Decimal) (start k : ℕ) : d.prefix start * 10 ^ k ≤ d.prefix (start + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Decimal.prefix, pow_succ, ← Nat.mul_assoc]
    omega

private theorem carry_le_of_canonical_bound {d e : Decimal} (upper : d.PrefixLE e) (canonical : e.Canonical)
    {start : ℕ} (nines : ∀ n ≥ start, (d.digit n).val = 9) : d.prefix start + 1 ≤ e.prefix start := by
  by_contra! notStrict
  have same (k : ℕ) : d.prefix (start + k) = e.prefix (start + k) := by
    induction k with
    | zero =>
      have bound := upper start
      rw [Nat.add_zero]
      omega
    | succ k ih =>
      have bound := upper (start + k + 1)
      rw [Decimal.prefix, Decimal.prefix, ih, nines _ (Nat.le_add_right start k)] at bound
      have digit := (e.digit (start + k)).isLt
      rw [← Nat.add_assoc, Decimal.prefix, Decimal.prefix, ih, nines _ (Nat.le_add_right start k)]
      omega
  obtain ⟨j, after, digit⟩ := canonical start
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le after
  have next := same (k + 1)
  rw [← Nat.add_assoc, Decimal.prefix, Decimal.prefix, same k, nines _ (Nat.le_add_right start k)] at next
  omega

theorem Decimal.exists_canonical_ceiling (d : Decimal) :
    ∃ e : Decimal, e.Canonical ∧ d.PrefixLE e ∧ ∀ t : Decimal, t.Canonical → d.PrefixLE t → e.PrefixLE t := by
  classical
  by_cases canonical : d.Canonical
  · exact ⟨d, canonical, fun _ => le_rfl, fun _ _ upper => upper⟩
  have tail : ∃ i, ∀ n ≥ i, (d.digit n).val = 9 := by
    unfold Canonical at canonical
    push Not at canonical
    obtain ⟨i, hi⟩ := canonical
    exact ⟨i, fun n hn => by have digit := (d.digit n).isLt; have lower := hi n hn; omega⟩
  let start := Nat.find tail
  have nines : ∀ n ≥ start, (d.digit n).val = 9 := Nat.find_spec tail
  have carry (n : ℕ) (atStart : n + 1 = start) : (d.digit n).val < 9 := by
    by_contra! enough
    have nine : (d.digit n).val = 9 := by have digit := (d.digit n).isLt; omega
    have min := Nat.find_min' tail (show ∀ j ≥ n, (d.digit j).val = 9 by
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | later
      · exact nine
      · exact nines j (by omega))
    omega
  let p (n : ℕ) := if n < start then d.prefix n else (d.prefix start + 1) * 10 ^ (n - start)
  let e := ofPrefixes p
  have ePrefix (n : ℕ) : e.prefix n = p n := ofPrefixes_prefix p (carry_prefixes_compatible d start carry) n
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i
    let n := max i start
    refine ⟨n, le_max_left _ _, ?_⟩
    change p (n + 1) % 10 < 9
    have after : start ≤ n := le_max_right _ _
    unfold p
    rw [ite_eq_right (by omega), show n + 1 - start = (n - start) + 1 by omega, pow_succ, ← Nat.mul_assoc,
      Nat.mul_mod_left]
    decide
  · intro n
    rw [ePrefix]
    unfold p
    by_cases earlier : n < start
    · rw [ite_eq_left earlier]
    · rw [ite_eq_right earlier]
      have eq := prefix_succ_add_one_mul_pow d nines (n - start)
      rw [Nat.add_sub_of_le (le_of_not_gt earlier)] at eq
      omega
  · intro t canonical upper n
    rw [ePrefix]
    unfold p
    by_cases earlier : n < start
    · rw [ite_eq_left earlier]
      exact upper n
    · rw [ite_eq_right earlier]
      have after := prefix_mul_pow_le t start (n - start)
      rw [Nat.add_sub_of_le (le_of_not_gt earlier)] at after
      exact (Nat.mul_le_mul_right _ (carry_le_of_canonical_bound upper canonical nines)).trans after

theorem Decimal.exists_canonical_sup {A : Set Decimal} (nonempty : A.Nonempty) {bound : Decimal}
    (bounded : ∀ d ∈ A, d.PrefixLE bound) :
    ∃ s : Decimal, s.Canonical ∧ (∀ d ∈ A, d.PrefixLE s) ∧
      ∀ b : Decimal, b.Canonical → (∀ d ∈ A, d.PrefixLE b) → s.PrefixLE b := by
  obtain ⟨raw, upper, attained⟩ := exists_greatest_prefixes nonempty bounded
  obtain ⟨s, canonical, carry, smallest⟩ := raw.exists_canonical_ceiling
  refine ⟨s, canonical, fun d inA n => (upper d inA n).trans (carry n), fun b hb upperB => smallest b hb ?_⟩
  intro n
  obtain ⟨d, inA, eq⟩ := attained n
  rw [← eq]
  exact upperB d inA n

theorem Decimal.exists_canonical_inf {A : Set Decimal} (nonempty : A.Nonempty)
    (canonicalMembers : ∀ d ∈ A, d.Canonical) :
    ∃ s : Decimal, s.Canonical ∧ (∀ d ∈ A, s.PrefixLE d) ∧
      ∀ b : Decimal, (∀ d ∈ A, b.PrefixLE d) → b.PrefixLE s := by
  obtain ⟨raw, lower, attained⟩ := exists_least_prefixes nonempty
  obtain ⟨s, canonical, carry, smallest⟩ := raw.exists_canonical_ceiling
  refine ⟨s, canonical, fun d inA => smallest d (canonicalMembers d inA) (lower d inA), ?_⟩
  intro b lowerB n
  obtain ⟨d, inA, eq⟩ := attained n
  exact (lowerB d inA n).trans (eq ▸ carry n)

private theorem nonzero_iff_prefix_positive (d : Decimal) : d.Nonzero ↔ ∃ n, 0 < d.prefix n := by
  constructor
  · rintro (whole | ⟨i, digit⟩)
    · exact ⟨0, whole⟩
    · refine ⟨i + 1, ?_⟩
      rw [Decimal.prefix]
      omega
  · rintro ⟨n, positive⟩
    induction n with
    | zero => exact Or.inl positive
    | succ n ih =>
      rw [Decimal.prefix] at positive
      by_cases digit : 0 < (d.digit n).val
      · exact Or.inr ⟨n, digit⟩
      · exact ih (by omega)

def SignedDecimal.Leq : SignedDecimal → SignedDecimal → Prop
  | .nonnegative d _, .nonnegative e _ => d.PrefixLE e
  | .negative d _ _, .negative e _ _ => e.PrefixLE d
  | .negative _ _ _, .nonnegative _ _ => True
  | .nonnegative _ _, .negative _ _ _ => False

theorem SignedDecimal.leq_iff_value_le (a b : SignedDecimal) : a.Leq b ↔ a.value ≤ b.value := by
  cases a with
  | nonnegative a ha =>
    cases b with
    | nonnegative b hb => exact Decimal.prefixLE_iff_value_le ha hb
    | negative b _ hpos =>
      change False ↔ a.value ≤ -b.value
      have negative := neg_lt_zero.mpr (b.nonzero_iff_value_positive.mp hpos)
      simp only [false_iff]
      exact not_le_of_gt (negative.trans_le a.value_nonnegative)
  | negative a ha hpos =>
    cases b with
    | nonnegative b _ =>
      change True ↔ -a.value ≤ b.value
      have negative := neg_lt_zero.mpr (a.nonzero_iff_value_positive.mp hpos)
      exact iff_of_true trivial (negative.le.trans b.value_nonnegative)
    | negative b hb _ =>
      change b.PrefixLE a ↔ -a.value ≤ -b.value
      rw [neg_le_neg_iff]
      exact Decimal.prefixLE_iff_value_le hb ha

theorem SignedDecimal.exists_least_upper_bound {A : Set SignedDecimal} (nonempty : A.Nonempty)
    {bound : SignedDecimal} (bounded : ∀ a ∈ A, a.Leq bound) :
    ∃ s : SignedDecimal, (∀ a ∈ A, a.Leq s) ∧ ∀ b, (∀ a ∈ A, a.Leq b) → s.Leq b := by
  classical
  let nonnegativePart : Set Decimal := {d | ∃ hd : d.Canonical, SignedDecimal.nonnegative d hd ∈ A}
  by_cases someNonnegative : nonnegativePart.Nonempty
  · have boundIsNonnegative : ∃ (b : Decimal) (hb : b.Canonical), bound = .nonnegative b hb := by
      cases bound with
      | nonnegative b hb => exact ⟨b, hb, rfl⟩
      | negative b hb pos =>
        obtain ⟨d, hd, inA⟩ := someNonnegative
        exact False.elim (bounded (.nonnegative d hd) inA)
    obtain ⟨b, hb, rfl⟩ := boundIsNonnegative
    have prefixBound : ∀ d ∈ nonnegativePart, d.PrefixLE b := by
      rintro d ⟨hd, inA⟩
      exact bounded (.nonnegative d hd) inA
    obtain ⟨s, hs, upper, least⟩ := Decimal.exists_canonical_sup someNonnegative prefixBound
    refine ⟨.nonnegative s hs, ?_, ?_⟩
    · intro a inA
      cases a with
      | nonnegative a ha => exact upper a ⟨ha, inA⟩
      | negative _ _ _ => trivial
    · intro a boundA
      cases a with
      | nonnegative a ha =>
        apply least a ha
        rintro d ⟨hd, inA⟩
        exact boundA (.nonnegative d hd) inA
      | negative a ha pos =>
        obtain ⟨d, hd, inA⟩ := someNonnegative
        exact boundA (.nonnegative d hd) inA
  · let magnitudes : Set Decimal := {d | ∃ (hd : d.Canonical) (pos : d.Nonzero), SignedDecimal.negative d hd pos ∈ A}
    have magnitude (a : SignedDecimal) (inA : a ∈ A) :
        ∃ (d : Decimal) (hd : d.Canonical) (pos : d.Nonzero), a = .negative d hd pos ∧ d ∈ magnitudes := by
      cases a with
      | nonnegative a ha => exact False.elim (someNonnegative ⟨a, ha, inA⟩)
      | negative d hd pos => exact ⟨d, hd, pos, rfl, hd, pos, inA⟩
    obtain ⟨a, ainA⟩ := nonempty
    obtain ⟨d, _, _, _, dinA⟩ := magnitude a ainA
    obtain ⟨s, hs, lower, greatest⟩ := Decimal.exists_canonical_inf (A := magnitudes) ⟨d, dinA⟩
      (fun _ ⟨hd, _, _⟩ => hd)
    have negativeUpper (b : Decimal) (hb : b.Canonical) (pos : b.Nonzero)
        (upper : ∀ a ∈ A, a.Leq (.negative b hb pos)) : b.PrefixLE s := by
      apply greatest b
      rintro d ⟨hd, dpos, inA⟩
      exact upper (.negative d hd dpos) inA
    by_cases pos : s.Nonzero
    · refine ⟨.negative s hs pos, ?_, ?_⟩
      · intro a inA
        obtain ⟨d, _, _, rfl, dinA⟩ := magnitude a inA
        exact lower d dinA
      · intro b upper
        cases b with
        | nonnegative _ _ => trivial
        | negative b hb bpos => exact negativeUpper b hb bpos upper
    · refine ⟨.nonnegative s hs, ?_, ?_⟩
      · intro a inA
        obtain ⟨_, _, _, rfl, _⟩ := magnitude a inA
        trivial
      · intro b upper
        cases b with
        | nonnegative b _ =>
          intro n
          have zero : s.prefix n = 0 := Nat.eq_zero_of_not_pos (fun p => pos ((nonzero_iff_prefix_positive s).mpr ⟨n, p⟩))
          rw [zero]
          exact Nat.zero_le _
        | negative b hb bpos =>
          obtain ⟨n, positive⟩ := (nonzero_iff_prefix_positive b).mp bpos
          exact pos ((nonzero_iff_prefix_positive s).mpr ⟨n, positive.trans_le (negativeUpper b hb bpos upper n)⟩)

theorem Decimal.exists_rational_between {d e : Decimal} (hd : d.Canonical) (he : e.Canonical)
    (ordered : d.value < e.value) : ∃ q : ℚ, d.value < (q : ℝ) ∧ (q : ℝ) < e.value := by
  obtain ⟨n, smaller⟩ := prefix_lt_iff_lexLess.mpr ((lexLess_iff_value_lt hd he).mpr ordered)
  obtain ⟨i, after, digit⟩ := hd n
  have stillBelow : d.upperEndpoint n ≤ e.truncation n := by
    unfold upperEndpoint truncation
    rw [← add_div]
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < (10 : ℝ) ^ n)).mpr
    exact_mod_cast Nat.succ_le_of_lt smaller
  have decreases : d.upperEndpoint (i + 1) < d.upperEndpoint i := by
    rw [d.upperEndpoint_succ]
    have positive : 0 < 9 - ((d.digit i).val : ℝ) := sub_pos.mpr (by exact_mod_cast digit)
    exact sub_lt_self _ (div_pos positive (by positivity))
  refine ⟨((d.prefix (i + 1) : ℚ) + 1) / 10 ^ (i + 1), ?_⟩
  have value : ((((d.prefix (i + 1) : ℚ) + 1) / 10 ^ (i + 1) : ℚ) : ℝ) = d.upperEndpoint (i + 1) := by
    push_cast
    rw [upperEndpoint, truncation, add_div]
  rw [value]
  exact ⟨value_lt_upperEndpoint hd _, decreases.trans_le
    ((d.upperEndpoint_antitone after).trans (stillBelow.trans (e.truncation_le_value n)))⟩

theorem SignedDecimal.exists_rational_between {a b : SignedDecimal} (ordered : a.value < b.value) :
    ∃ q : ℚ, a.value < (q : ℝ) ∧ (q : ℝ) < b.value := by
  cases a with
  | nonnegative a ha =>
    cases b with
    | nonnegative b hb => exact Decimal.exists_rational_between ha hb ordered
    | negative b _ hpos =>
      change a.value < -b.value at ordered
      have negative := neg_lt_zero.mpr (b.nonzero_iff_value_positive.mp hpos)
      exact False.elim ((not_lt_of_ge (negative.le.trans a.value_nonnegative)) ordered)
  | negative a ha hpos =>
    cases b with
    | nonnegative b hb =>
      change ∃ q : ℚ, -a.value < (q : ℝ) ∧ (q : ℝ) < b.value
      have negative := neg_lt_zero.mpr (a.nonzero_iff_value_positive.mp hpos)
      rcases b.value_nonnegative.eq_or_lt with hzero | pos
      · let zero : Decimal := ⟨0, fun _ => 0⟩
        have canonical : zero.Canonical := fun n => ⟨n, le_rfl, by change (0 : ℕ) < 9; decide⟩
        have zeroValue : zero.value = 0 := by
          have pref (n : ℕ) : zero.prefix n = 0 := by induction n <;> simp_all [zero, Decimal.prefix]
          apply le_antisymm _ zero.value_nonnegative
          exact zero.value_isLUB.2 (fun _ ⟨n, eq⟩ => by rw [← eq, Decimal.truncation, pref n, Nat.cast_zero, zero_div])
        obtain ⟨q, lower, upper⟩ := Decimal.exists_rational_between canonical ha
          (show zero.value < a.value by rw [zeroValue]; exact a.nonzero_iff_value_positive.mp hpos)
        refine ⟨-q, ?_⟩
        push_cast
        refine ⟨neg_lt_neg upper, ?_⟩
        rw [← hzero, neg_lt_zero]
        simpa only [zeroValue] using lower
      · exact ⟨0, by simpa using negative, by simpa using pos⟩
    | negative b hb _ =>
      have hbₐ : b.value < a.value := by
        change -a.value < -b.value at ordered
        exact neg_lt_neg_iff.mp ordered
      obtain ⟨q, lower, upper⟩ := Decimal.exists_rational_between hb ha hbₐ
      exact ⟨-q, by simpa [SignedDecimal.value] using neg_lt_neg upper,
        by simpa [SignedDecimal.value] using neg_lt_neg lower⟩

theorem SignedDecimal.exists_nat_above (a : SignedDecimal) : ∃ n : ℕ, a.value < (n : ℝ) := by
  cases a with
  | nonnegative a ha =>
    refine ⟨a.whole + 1, ?_⟩
    simpa [SignedDecimal.value, Decimal.upperEndpoint, Decimal.truncation, Decimal.prefix] using
      a.value_lt_upperEndpoint ha 0
  | negative a _ pos =>
    exact ⟨0, by simpa [SignedDecimal.value] using a.nonzero_iff_value_positive.mp pos⟩

end MathTraverse.DecimalReals
