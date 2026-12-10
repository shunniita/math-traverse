module

public import Lean

@[expose] public section

namespace MathTraverse.DecimalExpansion

structure LongDivision (denominator : Nat) where
  remainder : Nat → Nat
  digit : Nat → Nat
  remainder_lt : ∀ n, remainder n < denominator
  division_step : ∀ n, 10 * remainder n = denominator * digit n + remainder (n + 1)

def remainders (numerator denominator : Nat) : Nat → Nat
  | 0 => numerator % denominator
  | n + 1 => (10 * remainders numerator denominator n) % denominator

def longDivide (numerator denominator : Nat) (positive : 0 < denominator) :
    LongDivision denominator where
  remainder := remainders numerator denominator
  digit n := (10 * remainders numerator denominator n) / denominator
  remainder_lt
    | 0 => Nat.mod_lt _ positive
    | _ + 1 => Nat.mod_lt _ positive
  division_step n := (Nat.div_add_mod (10 * remainders numerator denominator n) denominator).symm

theorem not_eventually_nines {denominator : Nat} (expansion : LongDivision denominator) :
    ¬ ∃ start, ∀ n, expansion.digit (start + n) = 9 := by
  intro ⟨start, nines⟩
  have grows (n : Nat) :
      denominator - expansion.remainder (start + n) ≥ n + 1 := by
    induction n with
    | zero =>
      have h := expansion.remainder_lt start
      rw [Nat.add_zero]
      omega
    | succ n ih =>
      have step := expansion.division_step (start + n)
      rw [nines n] at step
      have h := expansion.remainder_lt (start + n)
      have h' := expansion.remainder_lt (start + (n + 1))
      rw [Nat.add_assoc] at step
      omega
  have h := grows denominator
  omega

theorem digit_lt_ten {denominator : Nat} (expansion : LongDivision denominator) (n : Nat) :
    expansion.digit n < 10 := by
  have h := expansion.remainder_lt n
  have hs := expansion.division_step n
  apply Nat.lt_of_not_ge
  intro hd
  have hm := Nat.mul_le_mul_left denominator hd
  rw [Nat.mul_comm denominator 10] at hm
  omega

private theorem step_unique {denominator : Nat} (expansion : LongDivision denominator) (n : Nat) :
    (10 * expansion.remainder n) / denominator = expansion.digit n ∧
    (10 * expansion.remainder n) % denominator = expansion.remainder (n + 1) := by
  have h := expansion.remainder_lt (n + 1)
  exact (Nat.div_mod_unique (by omega)).mpr
    ⟨by rw [Nat.add_comm, ← expansion.division_step n], h⟩

private theorem tails_eq_of_remainder_eq {denominator : Nat} (expansion : LongDivision denominator)
    {i j : Nat} (same : expansion.remainder i = expansion.remainder j) :
    ∀ n, expansion.digit (i + n) = expansion.digit (j + n) := by
  have repeats (n : Nat) : expansion.remainder (i + n) = expansion.remainder (j + n) := by
    induction n with
    | zero => simpa only [Nat.add_zero] using same
    | succ n ih =>
      have hi := (step_unique expansion (i + n)).2
      have hj := (step_unique expansion (j + n)).2
      rw [ih, hj] at hi
      exact hi.symm
  intro n
  rw [← (step_unique expansion (i + n)).1, ← (step_unique expansion (j + n)).1, repeats n]

private theorem repeated_value (size : Nat) (f : Nat → Nat)
    (bounded : ∀ i, i ≤ size → f i < size) :
    ∃ i j, i < j ∧ j ≤ size ∧ f i = f j := by
  induction size generalizing f with
  | zero => exact False.elim (Nat.not_lt_zero _ (bounded 0 (by omega)))
  | succ size ih =>
    by_cases h : ∃ i, i ≤ size ∧ f i = f (size + 1)
    · obtain ⟨i, hi, he⟩ := h
      exact ⟨i, size + 1, by omega, by omega, he⟩
    · let compress (v : Nat) := if v < f (size + 1) then v else v - 1
      have smaller (i : Nat) (hi : i ≤ size) : compress (f i) < size := by
        have hlast := bounded (size + 1) (by omega)
        have hcur := bounded i (by omega)
        have ne : f i ≠ f (size + 1) := fun e => h ⟨i, hi, e⟩
        unfold compress
        split <;> omega
      obtain ⟨i, j, hij, hj, he⟩ := ih (fun n => compress (f n)) smaller
      have ni : f i ≠ f (size + 1) := fun e => h ⟨i, by omega, e⟩
      have nj : f j ≠ f (size + 1) := fun e => h ⟨j, hj, e⟩
      have he' : f i = f j := by
        dsimp only [compress] at he
        split at he <;> split at he <;> omega
      exact ⟨i, j, hij, by omega, he'⟩

theorem zero_remainder_stays_zero {denominator : Nat} (expansion : LongDivision denominator)
    {start : Nat} (h : expansion.remainder start = 0) :
    ∀ n, expansion.remainder (start + n) = 0 ∧ expansion.digit (start + n) = 0 := by
  intro n
  have hr : expansion.remainder (start + n) = 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have next := (step_unique expansion (start + n)).2
      rw [ih, Nat.mul_zero, Nat.zero_mod] at next
      exact next.symm
  refine ⟨hr, ?_⟩
  have next := (step_unique expansion (start + n)).1
  rw [hr, Nat.mul_zero, Nat.zero_div] at next
  exact next.symm

theorem terminates_or_periodic {denominator : Nat} (expansion : LongDivision denominator) :
    (∃ n, expansion.remainder n = 0) ∨
      ∃ start period, 0 < period ∧ period ≤ denominator - 1 ∧
        ∀ n, expansion.digit (start + n) = expansion.digit (start + period + n) := by
  by_cases terminates : ∃ n, expansion.remainder n = 0
  · exact Or.inl terminates
  · have bounded (i : Nat) (_ : i ≤ denominator - 1) :
        expansion.remainder i - 1 < denominator - 1 := by
      have hr := expansion.remainder_lt i
      have h0 : expansion.remainder i ≠ 0 := fun he => terminates ⟨i, he⟩
      omega
    obtain ⟨i, j, hij, hj, same⟩ := repeated_value (denominator - 1) _ bounded
    have hi0 : expansion.remainder i ≠ 0 := fun h => terminates ⟨i, h⟩
    have hj0 : expansion.remainder j ≠ 0 := fun h => terminates ⟨j, h⟩
    refine Or.inr ⟨i, j - i, by omega, by omega, ?_⟩
    intro n
    have hj' : i + (j - i) = j := by omega
    rw [hj']
    exact tails_eq_of_remainder_eq expansion (by omega : expansion.remainder i = expansion.remainder j) n

def LongDivision.blockValue {denominator : Nat} (expansion : LongDivision denominator) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 10 * expansion.blockValue start n + expansion.digit (start + n)

theorem LongDivision.division_block {denominator : Nat} (expansion : LongDivision denominator)
    (start count : Nat) :
    10 ^ count * expansion.remainder start =
      denominator * expansion.blockValue start count + expansion.remainder (start + count) := by
  induction count with
  | zero => simp [LongDivision.blockValue]
  | succ n ih =>
    rw [Nat.pow_succ, LongDivision.blockValue]
    calc
      (10 ^ n * 10) * expansion.remainder start = 10 * (10 ^ n * expansion.remainder start) := by ac_rfl
      _ = 10 * (denominator * expansion.blockValue start n) + 10 * expansion.remainder (start + n) := by
        rw [ih, Nat.mul_add]
      _ = (denominator * (10 * expansion.blockValue start n) + denominator * expansion.digit (start + n)) +
          expansion.remainder (start + (n + 1)) := by
        rw [expansion.division_step, ← Nat.add_assoc, Nat.mul_left_comm 10 denominator, Nat.add_assoc start n 1]
      _ = _ := by rw [Nat.mul_add]

private theorem block_of_equation {denominator : Nat} (expansion : LongDivision denominator)
    {start count digits remainder : Nat} (bound : remainder < denominator)
    (equation : 10 ^ count * expansion.remainder start = denominator * digits + remainder) :
    expansion.blockValue start count = digits ∧ expansion.remainder (start + count) = remainder := by
  have positive : 0 < denominator := Nat.zero_lt_of_lt bound
  have actual := (Nat.div_mod_unique positive).mpr
    ⟨by rw [Nat.add_comm, ← expansion.division_block start count], expansion.remainder_lt (start + count)⟩
  have expected := (Nat.div_mod_unique positive).mpr ⟨by rw [Nat.add_comm, ← equation], bound⟩
  exact ⟨actual.1.symm.trans expected.1, actual.2.symm.trans expected.2⟩

theorem eventually_periodic_blocks_from_fraction {lead period initial repeating : Nat}
    (period_pos : 0 < period) (initial_bound : initial < 10 ^ lead) (repeat_bound : repeating < 10 ^ period - 1) :
    let scale := 10 ^ lead
    let cycle := 10 ^ period - 1
    let denominator := scale * cycle
    let numerator := initial * cycle + repeating
    ∃ positive : 0 < denominator,
      let expansion := longDivide numerator denominator positive
      expansion.blockValue 0 lead = initial ∧ expansion.blockValue lead period = repeating ∧
        ∀ n, expansion.digit (lead + n) = expansion.digit (lead + period + n) := by
  dsimp only
  let factor := 10 ^ lead
  let cycle := 10 ^ period - 1
  let denom := factor * cycle
  let num := initial * cycle + repeating
  have factor₀ : 0 < factor := Nat.pow_pos (by decide)
  have cycle₀ : 0 < cycle := Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.ne_of_gt period_pos) (by decide))
  have denom₀ : 0 < denom := Nat.mul_pos factor₀ cycle₀
  have num_lt : num < denom := calc
    _ < (initial + 1) * cycle := by
      change initial * cycle + repeating < (initial + 1) * cycle
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left repeat_bound _
    _ ≤ _ := Nat.mul_le_mul_right _ initial_bound
  let expansion := longDivide num denom denom₀
  have initialRemainder : expansion.remainder 0 = num := Nat.mod_eq_of_lt num_lt
  have scaledBound : factor * repeating < denom := Nat.mul_lt_mul_of_pos_left repeat_bound factor₀
  have firstEquation : 10 ^ lead * expansion.remainder 0 = denom * initial + factor * repeating := by
    rw [initialRemainder]
    change factor * (initial * cycle + repeating) = (factor * cycle) * initial + factor * repeating
    rw [Nat.mul_add]
    congr 1
    ac_rfl
  obtain ⟨first, rest⟩ := block_of_equation expansion scaledBound firstEquation
  rw [Nat.zero_add] at rest
  have periodPower : 10 ^ period = cycle + 1 := by
    dsimp only [cycle]
    have : 0 < 10 ^ period := Nat.pow_pos (by decide)
    omega
  have cycleEquation : 10 ^ period * expansion.remainder lead = denom * repeating + factor * repeating := by
    rw [rest, periodPower, Nat.add_mul, Nat.one_mul]
    change cycle * (factor * repeating) + _ = (factor * cycle) * repeating + _
    ac_rfl
  obtain ⟨second, sameRemainder⟩ := block_of_equation expansion scaledBound cycleEquation
  exact ⟨denom₀, first, second, tails_eq_of_remainder_eq expansion (rest.trans sameRemainder.symm)⟩

private theorem initial_remainder_eq {denominator : Nat} (a b : LongDivision denominator)
    (digits : ∀ n, a.digit n = b.digit n) : a.remainder 0 = b.remainder 0 := by
  have notLt (left right : LongDivision denominator)
      (same : ∀ n, left.digit n = right.digit n) :
      ¬ left.remainder 0 < right.remainder 0 := by
    intro h
    have grows (n : Nat) : right.remainder n - left.remainder n ≥ n + 1 := by
      induction n with
      | zero => omega
      | succ n ih =>
        have hleft := left.division_step n
        have hright := right.division_step n
        rw [same n] at hleft
        omega
    have hn := grows denominator
    have hb := right.remainder_lt denominator
    omega
  have hl := notLt a b digits
  have hr := notLt b a (fun n => (digits n).symm)
  omega

private def scale {denominator common : Nat} (a : LongDivision denominator)
    (k : Nat) (positive : 0 < k) (h : denominator * k = common) : LongDivision common where
  remainder n := a.remainder n * k
  digit := a.digit
  remainder_lt n := h ▸ Nat.mul_lt_mul_of_pos_right (a.remainder_lt n) positive
  division_step n := by
    have hs := congrArg (fun m => m * k) (a.division_step n)
    calc
      10 * (a.remainder n * k) = (10 * a.remainder n) * k := by ac_rfl
      _ = (denominator * a.digit n + a.remainder (n + 1)) * k := hs
      _ = common * a.digit n + a.remainder (n + 1) * k := by
        rw [← h, Nat.add_mul]
        congr 1
        ac_rfl

theorem fraction_eq_of_digits {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (whole : a / b = c / d)
    (digits : ∀ n, (longDivide a b hb).digit n = (longDivide c d hd).digit n) :
    a * d = b * c := by
  let left := scale (longDivide a b hb) d hd (common := b * d) rfl
  let right := scale (longDivide c d hd) b hb (common := b * d) (Nat.mul_comm d b)
  have h := initial_remainder_eq left right digits
  have hr : a % b * d = c % d * b := h
  calc
    a * d = (b * (a / b) + a % b) * d := by rw [Nat.div_add_mod]
    _ = b * d * (a / b) + a % b * d := by rw [Nat.add_mul]; congr 1; ac_rfl
    _ = b * d * (c / d) + c % d * b := by rw [whole, hr]
    _ = b * (d * (c / d) + c % d) := by
      rw [Nat.mul_add, Nat.mul_comm b (c % d), Nat.mul_assoc]
    _ = b * c := by rw [Nat.div_add_mod]

end MathTraverse.DecimalExpansion
