module

public import Lean

@[expose] public section

namespace MathTraverse.Diophantine

theorem gcd_remainder (a b : Int) : Int.gcd a b = Int.gcd b (a % b) := by
  calc
    Int.gcd a b = Int.gcd (b * (a / b) + a % b) b :=
      congrArg (fun t => Int.gcd t b) (Int.mul_ediv_add_emod a b).symm
    _ = Int.gcd (a % b) b := Int.gcd_mul_left_add_left _ _ _
    _ = Int.gcd b (a % b) := Int.gcd_comm _ _

theorem bezout (a b : Int) : ∃ x y : Int, a * x + b * y = (Int.gcd a b : Int) := by
  have aux (n : Nat) : ∀ a b : Int, b.natAbs = n →
      ∃ x y : Int, a * x + b * y = (Int.gcd a b : Int) := by
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro a b hb
      by_cases zero : b = 0
      · subst b
        rcases Int.natAbs_eq a with he | he
        · refine ⟨1, 0, ?_⟩
          simpa using he
        · refine ⟨-1, 0, ?_⟩
          simp only [Int.mul_neg, Int.mul_one, Int.zero_mul, Int.add_zero, Int.gcd_zero]
          omega
      · have nonneg := Int.emod_nonneg a zero
        have lt := Int.emod_lt a zero
        have shrinks : (a % b).natAbs < n := by
          have he := Int.natAbs_of_nonneg nonneg
          omega
        obtain ⟨x, y, step⟩ := ih _ shrinks b (a % b) rfl
        have division := Int.mul_ediv_add_emod a b
        refine ⟨y, x - (a / b) * y, ?_⟩
        rw [gcd_remainder]
        calc
          a * y + b * (x - (a / b) * y) = b * x + (a % b) * y := by
            have mulDivision := congrArg (fun t => t * y) division
            grind
          _ = (Int.gcd b (a % b) : Int) := step
  exact aux b.natAbs a b rfl

theorem solvable_iff_gcd_dvd (a b c : Int) :
    (∃ x y : Int, a * x + b * y = c) ↔ (Int.gcd a b : Int) ∣ c := by
  constructor
  · intro ⟨x, y, he⟩
    rw [← he]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_left a b))
      (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right a b))
  · intro ⟨k, hk⟩
    obtain ⟨x, y, he⟩ := bezout a b
    refine ⟨x * k, y * k, ?_⟩
    rw [hk, ← he]
    grind

theorem solutions (a b c x₀ y₀ x y : Int) (ha : a ≠ 0) (base : a * x₀ + b * y₀ = c) :
    a * x + b * y = c ↔
      ∃ t : Int, x = x₀ + (b / Int.gcd a b) * t ∧ y = y₀ - (a / Int.gcd a b) * t := by
  let g : Int := Int.gcd a b
  let a' := a / g
  let b' := b / g
  have hg : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b ha
  have hg0 : g ≠ 0 := by
    change (Int.gcd a b : Int) ≠ 0
    omega
  have hga : g * a' = a := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_left a b)
  have hgb : g * b' = b := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_right a b)
  have hcoprime : Int.gcd a' b' = 1 := Int.gcd_ediv_gcd_ediv_gcd hg
  obtain ⟨u, v, coprime⟩ := bezout a' b'
  rw [hcoprime] at coprime
  change a' * u + b' * v = 1 at coprime
  constructor
  · intro he
    have hzero : g * (a' * (x - x₀) + b' * (y - y₀)) = 0 := by
      rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, hga, hgb]
      grind
    have hnormalized : a' * (x - x₀) + b' * (y - y₀) = 0 :=
      (Int.mul_eq_zero.mp hzero).resolve_left hg0
    let t := v * (x - x₀) - u * (y - y₀)
    refine ⟨t, ?_, ?_⟩
    · have h1 := congrArg (fun z => z * (x - x₀)) coprime
      have h2 := congrArg (fun z => z * u) hnormalized
      change x = x₀ + b' * t
      dsimp only [t]
      grind
    · have h1 := congrArg (fun z => z * (y - y₀)) coprime
      have h2 := congrArg (fun z => z * v) hnormalized
      change y = y₀ - a' * t
      dsimp only [t]
      grind
  · intro ⟨t, hx, hy⟩
    change x = x₀ + b' * t at hx
    change y = y₀ - a' * t at hy
    have hcross : a * b' = b * a' := by
      rw [← hga, ← hgb]
      grind
    have hcancel := congrArg (fun z => z * t) hcross
    rw [hx, hy]
    grind

end MathTraverse.Diophantine
