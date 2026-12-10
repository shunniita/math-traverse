module

public import Lean

@[expose] public section

namespace MathTraverse.ComplexPairs

open Std Lean.Grind

abbrev Pair (R : Type) := R × R

variable {R : Type} [Field R]

def real (a : R) : Pair R := (a, 0)
def i : Pair R := (0, 1)
def add (z w : Pair R) : Pair R := (z.1 + w.1, z.2 + w.2)
def neg (z : Pair R) : Pair R := (-z.1, -z.2)
def mul (z w : Pair R) : Pair R := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def conjugate (z : Pair R) : Pair R := (z.1, -z.2)
def normSquared (z : Pair R) : R := z.1 ^ 2 + z.2 ^ 2

theorem add_comm (z w : Pair R) : add z w = add w z := by
  simp only [add, Prod.mk.injEq]
  grind

theorem add_assoc (z w u : Pair R) : add (add z w) u = add z (add w u) := by
  simp only [add, Prod.mk.injEq]
  grind

theorem add_zero (z : Pair R) : add z (real 0) = z := by
  rcases z with ⟨a, b⟩
  simp only [add, real, Prod.mk.injEq]
  grind

theorem add_neg (z : Pair R) : add z (neg z) = real 0 := by
  simp only [add, neg, real, Prod.mk.injEq]
  grind

theorem mul_comm (z w : Pair R) : mul z w = mul w z := by
  simp only [mul, Prod.mk.injEq]
  grind

theorem mul_assoc (z w u : Pair R) : mul (mul z w) u = mul z (mul w u) := by
  simp only [mul, Prod.mk.injEq]
  grind

theorem mul_add (z w u : Pair R) : mul z (add w u) = add (mul z w) (mul z u) := by
  simp only [mul, add, Prod.mk.injEq]
  grind

theorem mul_one (z : Pair R) : mul z (real 1) = z := by
  rcases z with ⟨a, b⟩
  simp only [mul, real, Prod.mk.injEq]
  grind

theorem i_squared : mul (i : Pair R) i = real (-1) := by
  simp only [mul, i, real, Prod.mk.injEq]
  grind

def iPower : Nat → Pair R
  | 0 => real 1
  | n + 1 => mul (iPower n) i

theorem iPower_two : (iPower 2 : Pair R) = real (-1) := by
  change mul (mul (real 1) i) i = real (-1)
  rw [mul_comm (real 1), mul_one, i_squared]

theorem iPower_three : (iPower 3 : Pair R) = neg i := by
  change mul (iPower 2) i = neg i
  rw [iPower_two]
  simp only [mul, real, i, neg, Prod.mk.injEq]
  grind

theorem iPower_four : (iPower 4 : Pair R) = real 1 := by
  change mul (iPower 3) i = real 1
  rw [iPower_three]
  simp only [mul, real, i, neg, Prod.mk.injEq]
  grind

theorem iPower_periodic (n : Nat) : (iPower (4 + n) : Pair R) = iPower n := by
  induction n with
  | zero => exact iPower_four
  | succ n ih =>
    change mul (iPower (4 + n)) i = mul (iPower n) i
    rw [ih]

theorem iPower_mod_four (n : Nat) : (iPower n : Pair R) = iPower (n % 4) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n < 4
    · rw [Nat.mod_eq_of_lt h]
    · have eq : n = 4 + (n - 4) := by omega
      calc
        iPower n = iPower (4 + (n - 4)) := congrArg iPower eq
        _ = iPower (n - 4) := iPower_periodic _
        _ = iPower ((n - 4) % 4) := ih _ (by omega)
        _ = iPower (n % 4) := congrArg iPower (by omega)

theorem iPower_even (n : Nat) : (iPower (2 * n) : Pair R) = real ((-1 : R) ^ n) := by
  induction n with
  | zero =>
    change real (1 : R) = real ((-1 : R) ^ 0)
    congr 1
    grind
  | succ n ih =>
    have h : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [h]
    change mul (mul (iPower (2 * n)) i) i = real ((-1 : R) ^ (n + 1))
    rw [ih, mul_assoc, i_squared]
    simp only [mul, real, Prod.mk.injEq, Semiring.pow_succ]
    grind

theorem iPower_odd (n : Nat) : (iPower (2 * n + 1) : Pair R) = (0, (-1 : R) ^ n) := by
  change mul (iPower (2 * n)) i = _
  rw [iPower_even]
  simp only [mul, real, i, Prod.mk.injEq]
  grind

theorem mul_conjugate (z : Pair R) : mul z (conjugate z) = real (normSquared z) := by
  simp only [mul, conjugate, real, normSquared, Prod.mk.injEq]
  grind

theorem normSquared_mul (z w : Pair R) : normSquared (mul z w) = normSquared z * normSquared w := by
  unfold normSquared mul
  dsimp
  grind

section Ordered

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem normSquared_pos {z : Pair R} (h : z ≠ real 0) : 0 < normSquared z := by
  have ha : 0 ≤ z.1 ^ 2 := OrderedRing.sq_nonneg
  have hb : 0 ≤ z.2 ^ 2 := OrderedRing.sq_nonneg
  by_cases h₀ : z.1 = 0
  · have h₁ : z.2 ≠ 0 := by
      intro he
      apply h
      exact Prod.ext h₀ he
    have hp := OrderedRing.sq_pos h₁
    unfold normSquared
    grind
  · have hp := OrderedRing.sq_pos h₀
    unfold normSquared
    grind

theorem inverse_exists (z : Pair R) (h : z ≠ real 0) :
    ∃ w, mul z w = real 1 := by
  have hp := normSquared_pos h
  have hn : normSquared z ≠ 0 := by grind
  let w : Pair R := (z.1 / normSquared z, -z.2 / normSquared z)
  refine ⟨w, ?_⟩
  have unit : (z.1 ^ 2 + z.2 ^ 2) * (normSquared z)⁻¹ = 1 :=
    Field.mul_inv_cancel hn
  dsimp only [w, mul, real]
  simp only [Prod.mk.injEq, Field.div_eq_mul_inv]
  grind

end Ordered

theorem no_compatible_strict_order
    (lt : Pair R → Pair R → Prop)
    (irrefl : ∀ z, ¬ lt z z)
    (asymm : ∀ {z w}, lt z w → ¬ lt w z)
    (trichotomy : ∀ z w, lt z w ∨ z = w ∨ lt w z)
    (positive_one : lt (real 0) (real 1))
    (translate : ∀ {z w}, lt z w → ∀ u, lt (add z u) (add w u))
    (positive_mul : ∀ {z w}, lt (real 0) z → lt (real 0) w → lt (real 0) (mul z w)) :
    False := by
  have zero_lt_neg_i (h : lt i (real 0)) : lt (real 0) (neg i) := by
    have ht := translate h (neg i)
    rw [add_neg, add_comm (real 0), add_zero] at ht
    exact ht
  have neg_one_lt_zero : lt (real (-1)) (real 0) := by
    have hn := translate positive_one (real (-1))
    have hs : add (real 0) (real (-1 : R)) = real (-1) := by
      rw [add_comm, add_zero]
    have hu : add (real (1 : R)) (real (-1)) = real 0 := by
      simp only [add, real, Prod.mk.injEq]
      grind
    rwa [hs, hu] at hn
  have neg_i_squared : mul (neg (i : Pair R)) (neg i) = real (-1) := by
    simp only [mul, neg, i, real, Prod.mk.injEq]
    grind
  rcases trichotomy (real 0) i with h | hz | hn
  · have hm := positive_mul h h
    rw [i_squared] at hm
    exact asymm hm neg_one_lt_zero
  · have he : (0 : R) = 1 := congrArg Prod.snd hz
    have h10 : real (1 : R) = real 0 := congrArg real he.symm
    exact irrefl (real 0) (h10 ▸ positive_one)
  · have hm := positive_mul (zero_lt_neg_i hn) (zero_lt_neg_i hn)
    rw [neg_i_squared] at hm
    exact asymm hm neg_one_lt_zero

end MathTraverse.ComplexPairs
