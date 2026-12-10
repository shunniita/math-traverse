module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic

@[expose] public section
namespace MathTraverse.SquareRootCoordinates

inductive SquareRootCoordinate : ℝ → Prop where
  | rational (q : ℚ) : SquareRootCoordinate (q : ℝ)
  | add {x y : ℝ} : SquareRootCoordinate x → SquareRootCoordinate y → SquareRootCoordinate (x + y)
  | mul {x y : ℝ} : SquareRootCoordinate x → SquareRootCoordinate y → SquareRootCoordinate (x * y)
  | neg {x : ℝ} : SquareRootCoordinate x → SquareRootCoordinate (-x)
  | inv {x : ℝ} : SquareRootCoordinate x → SquareRootCoordinate x⁻¹
  | sqrt {x : ℝ} : 0 ≤ x → SquareRootCoordinate x → SquareRootCoordinate (Real.sqrt x)

def realCoordinates : Subfield ℝ where
  carrier := {x | SquareRootCoordinate x}
  zero_mem' := by
    change SquareRootCoordinate (0 : ℝ)
    simpa only [Rat.cast_zero] using SquareRootCoordinate.rational 0
  one_mem' := by
    change SquareRootCoordinate (1 : ℝ)
    simpa only [Rat.cast_one] using SquareRootCoordinate.rational 1
  add_mem' := SquareRootCoordinate.add
  mul_mem' := SquareRootCoordinate.mul
  neg_mem' := SquareRootCoordinate.neg
  inv_mem' := fun _ hx => SquareRootCoordinate.inv hx

def complexCoordinates : Subfield ℂ where
  carrier := {z | z.re ∈ realCoordinates ∧ z.im ∈ realCoordinates}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := fun a b => ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
  mul_mem' := by
    intro x y hx hy
    show (x * y).re ∈ realCoordinates ∧ (x * y).im ∈ realCoordinates
    rw [Complex.mul_re, Complex.mul_im]
    exact ⟨sub_mem (mul_mem hx.1 hy.1) (mul_mem hx.2 hy.2), add_mem (mul_mem hx.1 hy.2) (mul_mem hx.2 hy.1)⟩
  neg_mem' := fun a => ⟨neg_mem a.1, neg_mem a.2⟩
  inv_mem' := by
    intro z h
    have sq : Complex.normSq z ∈ realCoordinates := add_mem (mul_mem h.1 h.1) (mul_mem h.2 h.2)
    show z⁻¹.re ∈ realCoordinates ∧ z⁻¹.im ∈ realCoordinates
    rw [Complex.inv_re, Complex.inv_im]
    exact ⟨div_mem h.1 sq, div_mem (neg_mem h.2) sq⟩

theorem complexCoordinates_square_root_closed {z : ℂ} (square : z ^ 2 ∈ complexCoordinates) : z ∈ complexCoordinates := by
  have realPart : (z ^ 2).re ∈ realCoordinates := square.1
  have imagPart : (z ^ 2).im ∈ realCoordinates := square.2
  have squareNorm : Complex.normSq (z ^ 2) ∈ realCoordinates :=
    add_mem (mul_mem realPart realPart) (mul_mem imagPart imagPart)
  have zNorm : Complex.normSq z ∈ realCoordinates := by
    have root : SquareRootCoordinate (Real.sqrt (Complex.normSq (z ^ 2))) :=
      SquareRootCoordinate.sqrt (Complex.normSq_nonneg _) squareNorm
    rw [pow_two z, Complex.normSq_mul, ← pow_two, Real.sqrt_sq (Complex.normSq_nonneg _)] at root
    exact root
  have realSquare : z.re ^ 2 = (Complex.normSq z + (z ^ 2).re) / 2 := by
    rw [pow_two z, Complex.mul_re, Complex.normSq_apply]
    ring
  have imagSquare : z.im ^ 2 = (Complex.normSq z - (z ^ 2).re) / 2 := by
    rw [pow_two z, Complex.mul_re, Complex.normSq_apply]
    ring
  have two : (2 : ℝ) ∈ realCoordinates := by norm_num
  have recover {x : ℝ} (hsq : x ^ 2 ∈ realCoordinates) : x ∈ realCoordinates := by
    have absMem : |x| ∈ realCoordinates := by
      rw [← Real.sqrt_sq_eq_abs]
      exact SquareRootCoordinate.sqrt (sq_nonneg x) hsq
    by_cases sign : 0 ≤ x
    · rwa [abs_of_nonneg sign] at absMem
    · rw [abs_of_neg (lt_of_not_ge sign)] at absMem
      simpa only [neg_neg] using neg_mem absMem
  exact ⟨recover (by rw [realSquare]; exact div_mem (add_mem zNorm realPart) two),
    recover (by rw [imagSquare]; exact div_mem (sub_mem zNorm realPart) two)⟩

end MathTraverse.SquareRootCoordinates
