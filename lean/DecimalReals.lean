module

public import Limits
public import DecimalExpansion

@[expose] public section

namespace MathTraverse.DecimalReals

open Set MathTraverse.Limits

structure Decimal where
  whole : ℕ
  digit : ℕ → Fin 10

def Decimal.Canonical (decimal : Decimal) : Prop :=
  ∀ start : ℕ, ∃ n ≥ start, (decimal.digit n).val < 9

def Decimal.prefix (decimal : Decimal) : ℕ → ℕ
  | 0 => decimal.whole
  | n + 1 => 10 * decimal.prefix n + (decimal.digit n).val

noncomputable def Decimal.truncation (decimal : Decimal) (n : ℕ) : ℝ := (decimal.prefix n : ℝ) / 10 ^ n

noncomputable def Decimal.upperEndpoint (decimal : Decimal) (n : ℕ) : ℝ := decimal.truncation n + 1 / 10 ^ n

noncomputable def Decimal.value (decimal : Decimal) : ℝ := sSup (range decimal.truncation)

theorem Decimal.truncation_succ (decimal : Decimal) (n : ℕ) :
    decimal.truncation (n + 1) = decimal.truncation n + ((decimal.digit n).val : ℝ) / 10 ^ (n + 1) := by
  simp only [Decimal.truncation, Decimal.prefix, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp [show (10 : ℝ) ^ n ≠ 0 by positivity]

theorem Decimal.upperEndpoint_succ (decimal : Decimal) (n : ℕ) :
    decimal.upperEndpoint (n + 1) = decimal.upperEndpoint n - (9 - ((decimal.digit n).val : ℝ)) / 10 ^ (n + 1) := by
  simp only [Decimal.upperEndpoint, decimal.truncation_succ n, pow_succ]
  field_simp [show (10 : ℝ) ^ n ≠ 0 by positivity]
  ring

theorem Decimal.truncation_monotone (decimal : Decimal) : Monotone decimal.truncation :=
  monotone_nat_of_le_succ fun n => by
    rw [decimal.truncation_succ]
    exact le_add_of_nonneg_right (by positivity)

theorem Decimal.upperEndpoint_antitone (decimal : Decimal) : Antitone decimal.upperEndpoint :=
  antitone_nat_of_succ_le fun n => by
    rw [decimal.upperEndpoint_succ]
    have digit : ((decimal.digit n).val : ℝ) ≤ 9 := by
      exact_mod_cast Nat.le_of_lt_succ (decimal.digit n).isLt
    exact sub_le_self _ (div_nonneg (sub_nonneg.mpr digit) (by positivity))

private theorem Decimal.cross_bound (decimal : Decimal) (n m : ℕ) : decimal.truncation n ≤ decimal.upperEndpoint m :=
  (decimal.truncation_monotone (le_max_left n m)).trans
    ((le_add_of_nonneg_right (by positivity : 0 ≤ (1 : ℝ) / 10 ^ max n m)).trans
      (decimal.upperEndpoint_antitone (le_max_right n m)))

theorem Decimal.value_isLUB (decimal : Decimal) : IsLUB (range decimal.truncation) decimal.value :=
  isLUB_csSup (range_nonempty _) ⟨decimal.upperEndpoint 0, fun _ ⟨n, eq⟩ => eq ▸ decimal.cross_bound n 0⟩

theorem Decimal.truncation_le_value (decimal : Decimal) (n : ℕ) : decimal.truncation n ≤ decimal.value :=
  decimal.value_isLUB.1 (mem_range_self n)

theorem Decimal.value_le_upperEndpoint (decimal : Decimal) (n : ℕ) : decimal.value ≤ decimal.upperEndpoint n :=
  decimal.value_isLUB.2 fun _ ⟨i, eq⟩ => eq ▸ decimal.cross_bound i n

theorem Decimal.value_nonnegative (decimal : Decimal) : 0 ≤ decimal.value :=
  (show 0 ≤ decimal.truncation 0 by unfold Decimal.truncation; positivity).trans (decimal.truncation_le_value 0)

theorem Decimal.value_lt_upperEndpoint {decimal : Decimal} (canonical : decimal.Canonical) (n : ℕ) :
    decimal.value < decimal.upperEndpoint n := by
  obtain ⟨k, beyond, digit⟩ := canonical n
  have pos : 0 < 9 - ((decimal.digit k).val : ℝ) := sub_pos.mpr (by exact_mod_cast digit)
  have step : decimal.upperEndpoint (k + 1) < decimal.upperEndpoint k := by
    rw [decimal.upperEndpoint_succ]
    exact sub_lt_self _ (div_pos pos (by positivity))
  exact (decimal.value_le_upperEndpoint (k + 1)).trans_lt (step.trans_le (decimal.upperEndpoint_antitone beyond))

private theorem place_bound (n : ℕ) : (n : ℝ) + 1 ≤ (10 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem width_le_reciprocal (n : ℕ) : (1 : ℝ) / 10 ^ n ≤ 1 / ((n : ℝ) + 1) :=
  one_div_le_one_div_of_le (by positivity) (place_bound n)

private theorem truncation_converges_of_between {decimal : Decimal} {value : ℝ}
    (lower : ∀ n, decimal.truncation n ≤ value) (upper : ∀ n, value ≤ decimal.upperEndpoint n) :
    SequenceConverges decimal.truncation value := by
  intro ε positive
  obtain ⟨N, bound⟩ := reciprocal_succ_converges ε positive
  refine ⟨N, fun n hn => ?_⟩
  have small : 1 / ((n : ℝ) + 1) < ε := by
    simpa only [sub_zero, abs_of_nonneg (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))] using bound n hn
  rw [abs_of_nonpos (sub_nonpos.mpr (lower n)), neg_sub]
  have h := upper n
  change value ≤ decimal.truncation n + 1 / (10 : ℝ) ^ n at h
  exact (show value - decimal.truncation n ≤ 1 / (10 : ℝ) ^ n by linarith).trans_lt
    ((width_le_reciprocal n).trans_lt small)

theorem Decimal.truncation_converges (decimal : Decimal) : SequenceConverges decimal.truncation decimal.value :=
  truncation_converges_of_between decimal.truncation_le_value decimal.value_le_upperEndpoint

theorem Decimal.prefix_eq_floor {decimal : Decimal} (canonical : decimal.Canonical) (n : ℕ) :
    ⌊(10 : ℝ) ^ n * decimal.value⌋₊ = decimal.prefix n := by
  have place : 0 < (10 : ℝ) ^ n := by positivity
  apply (Nat.floor_eq_iff (mul_nonneg place.le decimal.value_nonnegative)).mpr
  refine ⟨?_, ?_⟩
  · have lower := (div_le_iff₀ place).mp (decimal.truncation_le_value n)
    simpa only [mul_comm] using lower
  · have upper := decimal.value_lt_upperEndpoint canonical n
    change decimal.value < (decimal.prefix n : ℝ) / 10 ^ n + 1 / 10 ^ n at upper
    rw [← add_div] at upper
    simpa only [mul_comm] using (lt_div_iff₀ place).mp upper

noncomputable def realPrefix (x : ℝ) (n : ℕ) : ℕ := ⌊(10 : ℝ) ^ n * x⌋₊

private theorem realPrefix_digit_bounds {x : ℝ} (nonnegative : 0 ≤ x) (n : ℕ) :
    10 * realPrefix x n ≤ realPrefix x (n + 1) ∧ realPrefix x (n + 1) < 10 * realPrefix x n + 10 := by
  have nonnegativeScaled : 0 ≤ (10 : ℝ) ^ n * x := mul_nonneg (by positivity) nonnegative
  have nextNonnegative : 0 ≤ (10 : ℝ) ^ (n + 1) * x := mul_nonneg (by positivity) nonnegative
  have lower : (realPrefix x n : ℝ) ≤ (10 : ℝ) ^ n * x := Nat.floor_le nonnegativeScaled
  have upper : (10 : ℝ) ^ n * x < (realPrefix x n : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · apply (Nat.le_floor_iff nextNonnegative).mpr
    push_cast
    rw [pow_succ]
    linarith
  · apply (Nat.floor_lt nextNonnegative).mpr
    push_cast
    rw [pow_succ]
    linarith

noncomputable def ofNonnegativeReal (x : ℝ) (nonnegative : 0 ≤ x) : Decimal where
  whole := realPrefix x 0
  digit n := ⟨realPrefix x (n + 1) - 10 * realPrefix x n, by
    obtain ⟨_, upper⟩ := realPrefix_digit_bounds nonnegative n
    omega⟩

private theorem ofNonnegativeReal_prefix {x : ℝ} (nonnegative : 0 ≤ x) (n : ℕ) :
    (ofNonnegativeReal x nonnegative).prefix n = realPrefix x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 10 * (ofNonnegativeReal x nonnegative).prefix n + (realPrefix x (n + 1) - 10 * realPrefix x n) = _
    rw [ih]
    have lower := (realPrefix_digit_bounds nonnegative n).1
    omega

private theorem ofNonnegativeReal_bracket {x : ℝ} (nonnegative : 0 ≤ x) (n : ℕ) :
    (ofNonnegativeReal x nonnegative).truncation n ≤ x ∧ x < (ofNonnegativeReal x nonnegative).upperEndpoint n := by
  have place : 0 < (10 : ℝ) ^ n := by positivity
  have lower : (realPrefix x n : ℝ) ≤ (10 : ℝ) ^ n * x := Nat.floor_le (mul_nonneg place.le nonnegative)
  have upper : (10 : ℝ) ^ n * x < (realPrefix x n : ℝ) + 1 := Nat.lt_floor_add_one _
  simp only [Decimal.upperEndpoint, Decimal.truncation, ofNonnegativeReal_prefix, ← add_div]
  exact ⟨(div_le_iff₀ place).mpr (by simpa only [mul_comm] using lower),
    (lt_div_iff₀ place).mpr (by simpa only [mul_comm] using upper)⟩

theorem ofNonnegativeReal_value {x : ℝ} (nonnegative : 0 ≤ x) : (ofNonnegativeReal x nonnegative).value = x :=
  sequence_limit_unique (ofNonnegativeReal x nonnegative).truncation_converges
    (truncation_converges_of_between (fun n => (ofNonnegativeReal_bracket nonnegative n).1)
      (fun n => (ofNonnegativeReal_bracket nonnegative n).2.le))

theorem Decimal.value_eq_upperEndpoint_of_nines {decimal : Decimal} {start : ℕ}
    (nines : ∀ k, (decimal.digit (start + k)).val = 9) : decimal.value = decimal.upperEndpoint start := by
  have fixed (k : ℕ) : decimal.upperEndpoint (start + k) = decimal.upperEndpoint start := by
    induction k with
    | zero => rw [Nat.add_zero]
    | succ k ih =>
      change decimal.upperEndpoint ((start + k) + 1) = _
      rw [decimal.upperEndpoint_succ, nines k, show ((9 : ℕ) : ℝ) = 9 by norm_num, sub_self, zero_div, sub_zero, ih]
  apply le_antisymm (decimal.value_le_upperEndpoint start)
  by_contra! strict
  let gap := decimal.upperEndpoint start - decimal.value
  obtain ⟨N, bound⟩ := reciprocal_succ_converges gap (sub_pos.mpr strict)
  have small : 1 / (((start + N : ℕ) : ℝ) + 1) < gap := by
    simpa only [sub_zero, abs_of_nonneg (by positivity : 0 ≤ 1 / (((start + N : ℕ) : ℝ) + 1))] using
      bound (start + N) (by omega)
  have large : gap ≤ 1 / (10 : ℝ) ^ (start + N) := by
    unfold gap
    rw [← fixed N]
    change decimal.truncation (start + N) + 1 / (10 : ℝ) ^ (start + N) - decimal.value ≤ _
    linarith [decimal.truncation_le_value (start + N)]
  exact (not_lt_of_ge (large.trans (width_le_reciprocal (start + N)))) small

theorem ofNonnegativeReal_canonical {x : ℝ} (nonnegative : 0 ≤ x) : (ofNonnegativeReal x nonnegative).Canonical := by
  let decimal := ofNonnegativeReal x nonnegative
  intro start
  by_contra! allNines
  have nines (k : ℕ) : (decimal.digit (start + k)).val = 9 := by
    have lower : 9 ≤ (decimal.digit (start + k)).val := allNines (start + k) (Nat.le_add_right start k)
    have digit := (decimal.digit (start + k)).isLt
    omega
  have equality := Decimal.value_eq_upperEndpoint_of_nines nines
  rw [show decimal.value = x from ofNonnegativeReal_value nonnegative] at equality
  exact (ne_of_lt (ofNonnegativeReal_bracket nonnegative start).2) equality

theorem Decimal.canonical_value_injective {d e : Decimal} (hd : d.Canonical) (he : e.Canonical)
    (equal : d.value = e.value) : d = e := by
  have prefixesEqual (n : ℕ) : d.prefix n = e.prefix n := by
    rw [← Decimal.prefix_eq_floor hd, ← Decimal.prefix_eq_floor he, equal]
  have whole : d.whole = e.whole := prefixesEqual 0
  have digits : d.digit = e.digit := by
    funext n
    apply Fin.ext
    have next := prefixesEqual (n + 1)
    simp only [Decimal.prefix, prefixesEqual n] at next
    exact Nat.add_left_cancel next
  cases d
  cases e
  simp_all

noncomputable def nonnegativeRealEquiv : {d : Decimal // d.Canonical} ≃ {x : ℝ // 0 ≤ x} :=
  Equiv.ofBijective (fun d => ⟨d.val.value, d.val.value_nonnegative⟩)
    ⟨fun d e eq => Subtype.ext (Decimal.canonical_value_injective d.property e.property (congrArg Subtype.val eq)),
      fun x => ⟨⟨ofNonnegativeReal x.val x.property, ofNonnegativeReal_canonical x.property⟩,
        Subtype.ext (ofNonnegativeReal_value x.property)⟩⟩

def Decimal.LexLess (d e : Decimal) : Prop := d.whole < e.whole ∨
  (d.whole = e.whole ∧ ∃ i, (∀ j < i, d.digit j = e.digit j) ∧ (d.digit i).val < (e.digit i).val)

theorem Decimal.prefix_eq_of_digits_eq {d e : Decimal} (whole : d.whole = e.whole) (n : ℕ)
    (digits : ∀ i < n, d.digit i = e.digit i) : d.prefix n = e.prefix n := by
  induction n with
  | zero => exact whole
  | succ n ih =>
    simp only [Decimal.prefix, ih (fun i hi => digits i (Nat.lt_succ_of_lt hi)), digits n (Nat.lt_succ_self _)]

private theorem value_lt_of_prefix_lt {d e : Decimal} (canonical : d.Canonical) {n : ℕ}
    (smaller : d.prefix n < e.prefix n) : d.value < e.value := by
  have inside : d.upperEndpoint n ≤ e.truncation n := by
    unfold Decimal.upperEndpoint Decimal.truncation
    rw [← add_div]
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < (10 : ℝ) ^ n)).mpr
    exact_mod_cast Nat.succ_le_of_lt smaller
  exact (d.value_lt_upperEndpoint canonical n).trans_le (inside.trans (e.truncation_le_value n))

private theorem value_lt_of_lex {d e : Decimal} (canonical : d.Canonical) (ordered : d.LexLess e) :
    d.value < e.value := by
  rcases ordered with whole | ⟨whole, i, initial, digit⟩
  · exact value_lt_of_prefix_lt canonical (n := 0) whole
  · apply value_lt_of_prefix_lt canonical (n := i + 1)
    rw [Decimal.prefix, Decimal.prefix, Decimal.prefix_eq_of_digits_eq whole i initial]
    exact Nat.add_lt_add_left digit _

private theorem lex_trichotomy (d e : Decimal) : d.LexLess e ∨ d = e ∨ e.LexLess d := by
  classical
  rcases lt_trichotomy d.whole e.whole with smaller | whole | larger
  · exact Or.inl (Or.inl smaller)
  · by_cases different : ∃ n, d.digit n ≠ e.digit n
    · let i := Nat.find different
      have initial (j : ℕ) (hj : j < i) : d.digit j = e.digit j := by
        by_contra h
        exact (not_le_of_gt hj) (Nat.find_min' different h)
      have digit : (d.digit i).val ≠ (e.digit i).val := fun h => Nat.find_spec different (Fin.ext h)
      rcases lt_or_gt_of_ne digit with smaller | larger
      · exact Or.inl (Or.inr ⟨whole, i, initial, smaller⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨whole.symm, i, fun j hj => (initial j hj).symm, larger⟩))
    · have digits : d.digit = e.digit := funext fun n => not_not.mp (fun h => different ⟨n, h⟩)
      exact Or.inr (Or.inl (by cases d; cases e; simp_all))
  · exact Or.inr (Or.inr (Or.inl larger))

theorem Decimal.lexLess_iff_value_lt {d e : Decimal} (hd : d.Canonical) (he : e.Canonical) :
    d.LexLess e ↔ d.value < e.value := by
  refine ⟨value_lt_of_lex hd, fun inequality => ?_⟩
  rcases lex_trichotomy d e with lt | rfl | gt
  · exact lt
  · exact False.elim (lt_irrefl _ inequality)
  · exact False.elim ((not_lt_of_gt (value_lt_of_lex he gt)) inequality)

private theorem sup_of_truncation_limit {seq : ℕ → ℝ} {value : ℝ} (mono : Monotone seq)
    (converges : SequenceConverges seq value) (bound : ∀ n, seq n ≤ value) : sSup (range seq) = value :=
  sequence_limit_unique
    (monotone_sequence_converges_to_sup mono ⟨value, fun _ ⟨n, eq⟩ => eq ▸ bound n⟩) converges

theorem Decimal.sup_truncated_sum (d e : Decimal) :
    sSup (range (fun n => d.truncation n + e.truncation n)) = d.value + e.value := by
  apply sup_of_truncation_limit
  · intro a b order
    exact add_le_add (d.truncation_monotone order) (e.truncation_monotone order)
  · exact (sequence_limit_arithmetic d.truncation_converges e.truncation_converges).1
  · intro n
    exact add_le_add (d.truncation_le_value n) (e.truncation_le_value n)

theorem Decimal.sup_truncated_product (d e : Decimal) :
    sSup (range (fun n => d.truncation n * e.truncation n)) = d.value * e.value := by
  have nonnegative (decimal : Decimal) (n : ℕ) : 0 ≤ decimal.truncation n := by unfold Decimal.truncation; positivity
  apply sup_of_truncation_limit
  · intro a b order
    exact mul_le_mul (d.truncation_monotone order) (e.truncation_monotone order) (nonnegative e a) (nonnegative d b)
  · exact (sequence_limit_arithmetic d.truncation_converges e.truncation_converges).2.1
  · intro n
    exact mul_le_mul (d.truncation_le_value n) (e.truncation_le_value n) (nonnegative e n) d.value_nonnegative

def Decimal.shift (decimal : Decimal) (start : ℕ) : Decimal :=
  ⟨0, fun i => decimal.digit (start + i)⟩

private theorem Decimal.prefix_shift (decimal : Decimal) (start n : ℕ) :
    decimal.prefix (start + n) = decimal.prefix start * 10 ^ n + (decimal.shift start).prefix n := by
  induction n with
  | zero => simp [Decimal.prefix, Decimal.shift]
  | succ n ih =>
    rw [← Nat.add_assoc, Decimal.prefix, ih, Nat.pow_succ, Decimal.prefix]
    change 10 * (decimal.prefix start * 10 ^ n + (decimal.shift start).prefix n) +
      (decimal.digit (start + n)).val = decimal.prefix start * (10 ^ n * 10) +
        (10 * (decimal.shift start).prefix n + (decimal.digit (start + n)).val)
    ring

theorem Decimal.truncation_shift (decimal : Decimal) (start n : ℕ) :
    decimal.truncation (start + n) = decimal.truncation start + (decimal.shift start).truncation n / 10 ^ start := by
  simp only [Decimal.truncation, decimal.prefix_shift start n, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, pow_add]
  field_simp [show (10 : ℝ) ^ start ≠ 0 by positivity, show (10 : ℝ) ^ n ≠ 0 by positivity]

theorem Decimal.value_shift (decimal : Decimal) (start : ℕ) :
    decimal.value = decimal.truncation start + (decimal.shift start).value / 10 ^ start := by
  have reindexed : SequenceConverges (fun n => decimal.truncation (start + n)) decimal.value := by
    intro ε positive
    obtain ⟨N, close⟩ := decimal.truncation_converges ε positive
    exact ⟨N, fun n hn => close (start + n) (by omega)⟩
  have constant (x : ℝ) : SequenceConverges (fun _ => x) x := by
    intro ε positive
    exact ⟨0, fun _ _ => by simpa only [sub_self, abs_zero] using positive⟩
  have fraction := (sequence_limit_arithmetic (decimal.shift start).truncation_converges (constant (10 ^ start))).2.2
    (by positivity)
  have total := (sequence_limit_arithmetic (constant (decimal.truncation start)) fraction).1
  rw [show (fun n => decimal.truncation (start + n)) =
    (fun n => decimal.truncation start + (decimal.shift start).truncation n / 10 ^ start) from
    funext (decimal.truncation_shift start)] at reindexed
  exact sequence_limit_unique reindexed total

def Decimal.EventuallyPeriodic (decimal : Decimal) : Prop :=
  ∃ start period, 0 < period ∧ ∀ n, decimal.digit (start + n) = decimal.digit (start + period + n)

theorem Decimal.rational_value_of_periodic {decimal : Decimal} (periodic : decimal.EventuallyPeriodic) :
    decimal.value ∈ range ((↑) : ℚ → ℝ) := by
  obtain ⟨start, period, positive, recurring⟩ := periodic
  let tail := decimal.shift start
  have periodicTail : tail.shift period = tail := by
    change (⟨0, fun i => decimal.digit (start + (period + i))⟩ : Decimal) =
      ⟨0, fun i => decimal.digit (start + i)⟩
    congr 1
    funext i
    rw [← Nat.add_assoc, ← recurring i]
  have equation := tail.value_shift period
  rw [periodicTail] at equation
  have denominator : 0 < (10 : ℝ) ^ period - 1 := by
    have h := place_bound period
    linarith [show (0 : ℝ) < (period : ℝ) from Nat.cast_pos.mpr positive]
  have tailValue : tail.value = (tail.prefix period : ℝ) / (10 ^ period - 1) := by
    apply (eq_div_iff denominator.ne').mpr
    unfold Decimal.truncation at equation
    field_simp [show (10 : ℝ) ^ period ≠ 0 by positivity] at equation
    nlinarith only [equation]
  refine ⟨(decimal.prefix start : ℚ) / 10 ^ start +
    ((tail.prefix period : ℚ) / (10 ^ period - 1)) / 10 ^ start, ?_⟩
  push_cast
  rw [← tailValue, decimal.value_shift start]
  rfl

open MathTraverse.DecimalExpansion in
def ofFraction (numerator denominator : ℕ) (positive : 0 < denominator) : Decimal where
  whole := numerator / denominator
  digit n := ⟨(longDivide numerator denominator positive).digit n,
    digit_lt_ten (longDivide numerator denominator positive) n⟩

open MathTraverse.DecimalExpansion in
theorem ofFraction_canonical (numerator denominator : ℕ) (positive : 0 < denominator) :
    (ofFraction numerator denominator positive).Canonical := by
  intro start
  by_contra! nines
  let expansion := longDivide numerator denominator positive
  apply not_eventually_nines expansion
  refine ⟨start, fun n => ?_⟩
  have h : 9 ≤ expansion.digit (start + n) := nines (start + n) (by omega)
  have small := digit_lt_ten expansion (start + n)
  omega

open MathTraverse.DecimalExpansion in
private theorem ofFraction_prefix_remainder (numerator denominator : ℕ) (positive : 0 < denominator) (n : ℕ) :
    10 ^ n * numerator = denominator * (ofFraction numerator denominator positive).prefix n +
      (longDivide numerator denominator positive).remainder n := by
  let decimal := ofFraction numerator denominator positive
  let expansion := longDivide numerator denominator positive
  induction n with
  | zero =>
    change 10 ^ (0 : ℕ) * numerator = denominator * (numerator / denominator) + numerator % denominator
    rw [pow_zero, one_mul, Nat.div_add_mod]
  | succ n ih =>
    change 10 ^ (n + 1) * numerator =
      denominator * (10 * decimal.prefix n + expansion.digit n) + expansion.remainder (n + 1)
    change 10 ^ n * numerator = denominator * decimal.prefix n + expansion.remainder n at ih
    calc
      _ = 10 * (10 ^ n * numerator) := by rw [Nat.pow_succ]; ac_rfl
      _ = 10 * (denominator * decimal.prefix n) + 10 * expansion.remainder n := by rw [ih, Nat.mul_add]
      _ = _ := by rw [expansion.division_step, Nat.mul_add]; ring

open MathTraverse.DecimalExpansion in
theorem ofFraction_value (numerator denominator : ℕ) (positive : 0 < denominator) :
    (ofFraction numerator denominator positive).value = (numerator : ℝ) / (denominator : ℝ) := by
  let decimal := ofFraction numerator denominator positive
  let expansion := longDivide numerator denominator positive
  have denom₀ : (0 : ℝ) < denominator := Nat.cast_pos.mpr positive
  have bracket (n : ℕ) : decimal.truncation n ≤ (numerator : ℝ) / (denominator : ℝ) ∧
      (numerator : ℝ) / (denominator : ℝ) ≤ decimal.upperEndpoint n := by
    have place₀ : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
    have equation : (10 : ℝ) ^ n * (numerator : ℝ) =
        (denominator : ℝ) * (decimal.prefix n : ℝ) + (expansion.remainder n : ℝ) := by
      exact_mod_cast ofFraction_prefix_remainder numerator denominator positive n
    have rem₀ := Nat.cast_nonneg (α := ℝ) (expansion.remainder n)
    have rem_lt : (expansion.remainder n : ℝ) < denominator := Nat.cast_lt.mpr (expansion.remainder_lt n)
    constructor
    · apply (div_le_div_iff₀ place₀ denom₀).mpr
      linarith
    · unfold Decimal.upperEndpoint Decimal.truncation
      rw [← add_div]
      apply (div_le_div_iff₀ denom₀ place₀).mpr
      linarith
  exact sequence_limit_unique decimal.truncation_converges
    (truncation_converges_of_between (fun n => (bracket n).1) (fun n => (bracket n).2))

open MathTraverse.DecimalExpansion in
theorem ofFraction_periodic (numerator denominator : ℕ) (positive : 0 < denominator) :
    (ofFraction numerator denominator positive).EventuallyPeriodic := by
  let expansion := longDivide numerator denominator positive
  rcases terminates_or_periodic expansion with ⟨start, zero⟩ | ⟨start, period, pos, _, recurring⟩
  · refine ⟨start, 1, by decide, fun n => Fin.ext ?_⟩
    change expansion.digit (start + n) = expansion.digit (start + 1 + n)
    rw [(zero_remainder_stays_zero expansion zero n).2, show start + 1 + n = start + (n + 1) by omega,
      (zero_remainder_stays_zero expansion zero (n + 1)).2]
  · exact ⟨start, period, pos, fun n => Fin.ext (recurring n)⟩

theorem Decimal.rational_value_iff_periodic {decimal : Decimal} (canonical : decimal.Canonical) :
    decimal.value ∈ range ((↑) : ℚ → ℝ) ↔ decimal.EventuallyPeriodic := by
  refine ⟨?_, rational_value_of_periodic⟩
  rintro ⟨q, value⟩
  have denom₀ : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
  have ratio : (q.num : ℝ) / (q.den : ℝ) = decimal.value := by
    rw [← Rat.cast_def, value]
  have num₀ : 0 ≤ q.num := by
    have nonnegative := decimal.value_nonnegative
    rw [← ratio] at nonnegative
    have scaled := (le_div_iff₀ denom₀).mp nonnegative
    rw [zero_mul] at scaled
    exact_mod_cast scaled
  have num : (q.num.toNat : ℝ) = (q.num : ℝ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg num₀]
  have same : decimal = ofFraction q.num.toNat q.den q.den_pos :=
    canonical_value_injective canonical (ofFraction_canonical _ _ q.den_pos) (by
      rw [ofFraction_value, num, ratio])
  rw [same]
  exact ofFraction_periodic _ _ q.den_pos

noncomputable def Decimal.normalized (decimal : Decimal) : {d : Decimal // d.Canonical} :=
  ⟨ofNonnegativeReal decimal.value decimal.value_nonnegative, ofNonnegativeReal_canonical decimal.value_nonnegative⟩

theorem Decimal.normalized_value (decimal : Decimal) : decimal.normalized.val.value = decimal.value :=
  ofNonnegativeReal_value decimal.value_nonnegative

example : ({ whole := 0, digit := fun _ => 9 } : Decimal).value = 1 := by
  rw [Decimal.value_eq_upperEndpoint_of_nines (start := 0) (fun _ => rfl)]
  norm_num [Decimal.upperEndpoint, Decimal.truncation, Decimal.prefix]

def Decimal.Nonzero (decimal : Decimal) : Prop := 0 < decimal.whole ∨ ∃ i, 0 < (decimal.digit i).val

theorem Decimal.nonzero_iff_value_positive (decimal : Decimal) : decimal.Nonzero ↔ 0 < decimal.value := by
  constructor
  · rintro (whole | ⟨i, digit⟩)
    · have positive : 0 < decimal.truncation 0 := by
        simpa [Decimal.truncation, Decimal.prefix] using (Nat.cast_pos.mpr whole : (0 : ℝ) < decimal.whole)
      exact positive.trans_le (decimal.truncation_le_value 0)
    · have nonnegative : 0 ≤ decimal.truncation i := by unfold Decimal.truncation; positivity
      have increment : 0 < ((decimal.digit i).val : ℝ) / (10 : ℝ) ^ (i + 1) :=
        div_pos (Nat.cast_pos.mpr digit) (by positivity)
      have positive : 0 < decimal.truncation (i + 1) := by
        rw [decimal.truncation_succ]
        exact add_pos_of_nonneg_of_pos nonnegative increment
      exact positive.trans_le (decimal.truncation_le_value (i + 1))
  · intro positive
    by_contra allZero
    have whole : decimal.whole = 0 := Nat.eq_zero_of_not_pos (fun h => allZero (Or.inl h))
    have digit (i : ℕ) : (decimal.digit i).val = 0 := Nat.eq_zero_of_not_pos (fun h => allZero (Or.inr ⟨i, h⟩))
    have pref (n : ℕ) : decimal.prefix n = 0 := by
      induction n with
      | zero => exact whole
      | succ n ih => simp only [Decimal.prefix, ih, digit n, Nat.mul_zero, Nat.add_zero]
    have value : decimal.value ≤ 0 := decimal.value_isLUB.2 fun _ ⟨n, eq⟩ => by
      rw [← eq, Decimal.truncation, pref n, Nat.cast_zero, zero_div]
    exact (not_le_of_gt positive) value

inductive SignedDecimal where
  | nonnegative (decimal : Decimal) (canonical : decimal.Canonical)
  | negative (decimal : Decimal) (canonical : decimal.Canonical) (nonzero : decimal.Nonzero)

noncomputable def SignedDecimal.value : SignedDecimal → ℝ
  | .nonnegative decimal _ => decimal.value
  | .negative decimal _ _ => -decimal.value

def SignedDecimal.EventuallyPeriodic : SignedDecimal → Prop
  | .nonnegative decimal _ => decimal.EventuallyPeriodic
  | .negative decimal _ _ => decimal.EventuallyPeriodic

theorem SignedDecimal.rational_value_iff_periodic (a : SignedDecimal) :
    a.value ∈ range ((↑) : ℚ → ℝ) ↔ a.EventuallyPeriodic := by
  cases a with
  | nonnegative d hd => exact Decimal.rational_value_iff_periodic hd
  | negative d hd _ =>
    change -d.value ∈ range ((↑) : ℚ → ℝ) ↔ d.EventuallyPeriodic
    rw [← Decimal.rational_value_iff_periodic hd]
    constructor
    · rintro ⟨q, h⟩
      exact ⟨-q, by simpa only [Rat.cast_neg, neg_neg] using congrArg Neg.neg h⟩
    · rintro ⟨q, h⟩
      exact ⟨-q, by simpa only [Rat.cast_neg] using congrArg Neg.neg h⟩

noncomputable def signedRealEquiv : SignedDecimal ≃ ℝ := Equiv.ofBijective SignedDecimal.value (by
  constructor
  · intro a b equal
    cases a with
    | nonnegative a ha =>
      cases b with
      | nonnegative b hb =>
        have eq := Decimal.canonical_value_injective ha hb equal
        subst b
        rfl
      | negative b hb hpos =>
        change a.value = -b.value at equal
        linarith [a.value_nonnegative, b.nonzero_iff_value_positive.mp hpos]
    | negative a ha hpos =>
      cases b with
      | nonnegative b hb =>
        change -a.value = b.value at equal
        linarith [b.value_nonnegative, a.nonzero_iff_value_positive.mp hpos]
      | negative b hb hposb =>
        have h : -a.value = -b.value := equal
        have eq := Decimal.canonical_value_injective ha hb (neg_injective h)
        subst b
        rfl
  · intro x
    rcases le_or_gt 0 x with positive | negative
    · exact ⟨.nonnegative (ofNonnegativeReal x positive) (ofNonnegativeReal_canonical positive),
        ofNonnegativeReal_value positive⟩
    · have pos : 0 < -x := neg_pos.mpr negative
      let decimal := ofNonnegativeReal (-x) pos.le
      have value := ofNonnegativeReal_value pos.le
      have nonzero : decimal.Nonzero := decimal.nonzero_iff_value_positive.mpr (by rwa [value])
      refine ⟨.negative decimal (ofNonnegativeReal_canonical pos.le) nonzero, ?_⟩
      change -decimal.value = x
      rw [value, neg_neg])

end MathTraverse.DecimalReals
