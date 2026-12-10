module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace MathTraverse.FloatingPointRounding

def roundNearestEven (x : ℚ) : ℤ :=
  let lower := ⌊x⌋
  let fraction := x - lower
  if fraction < 1 / 2 then lower
  else if 1 / 2 < fraction then lower + 1
  else if lower % 2 = 0 then lower else lower + 1

theorem round_nearest_even_error (x : ℚ) : |x - (roundNearestEven x : ℚ)| ≤ 1 / 2 := by
  have lower := Int.floor_le x
  have upper := Int.lt_floor_add_one x
  unfold roundNearestEven
  dsimp only
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

def roundGrid (step x : ℚ) : ℚ := (roundNearestEven (x / step) : ℚ) * step

def roundDyadic (places : ℕ) (x : ℚ) : ℚ := roundGrid (1 / 2 ^ places) x

theorem round_grid_error (step x : ℚ) (positive : 0 < step) : |x - roundGrid step x| ≤ step / 2 := by
  have difference : x - roundGrid step x = (x / step - (roundNearestEven (x / step) : ℚ)) * step := by
    rw [roundGrid, sub_mul, div_mul_cancel₀ _ positive.ne']
  rw [difference, abs_mul, abs_of_pos positive]
  calc
    _ ≤ (1 / 2) * step := mul_le_mul_of_nonneg_right (round_nearest_even_error (x / step)) positive.le
    _ = step / 2 := by ring

theorem binary64_decimal_sum :
    roundDyadic 54 (roundDyadic 56 (1 / 10) + roundDyadic 55 (1 / 5)) = 5404319552844596 / 2 ^ 54 ∧
      roundDyadic 54 (3 / 10) = 5404319552844595 / 2 ^ 54 := by
  have floorMidpoint : ⌊(10808639105689191 / 2 : ℚ)⌋ = 5404319552844595 := by
    calc
      _ = (10808639105689191 : ℤ) / 2 := by
        simpa only [Int.cast_ofNat, Nat.cast_ofNat] using Rat.floor_intCast_div_natCast 10808639105689191 2
      _ = _ := by decide
  simp only [Rat.floor_def'] at floorMidpoint
  norm_num [roundDyadic, roundGrid, roundNearestEven, Rat.floor_def']
  rw [floorMidpoint]
  norm_num

theorem binary64_addition_example_not_associative :
    let a : ℚ := 10000000000000000
    roundDyadic 52 (roundGrid 2 (a - a) + 1) = 1 ∧
      roundDyadic 52 (a + roundGrid 2 (-a + 1)) = 0 := by
  norm_num [roundDyadic, roundGrid, roundNearestEven, Rat.floor_def']

end MathTraverse.FloatingPointRounding
