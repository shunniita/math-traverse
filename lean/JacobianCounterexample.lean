module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace MathTraverse.JacobianCounterexample

open MvPolynomial

abbrev Point := Fin 3 → ℂ
abbrev Poly := MvPolynomial (Fin 3) ℂ

/-- Alpöge's map, in the coordinates of equation (1) in Tao's exposition. -/
noncomputable def components : Fin 3 → Poly :=
  let x := X 0
  let y := X 1
  let z := X 2
  let u := 1 + x * y
  ![u ^ 3 * z + y ^ 2 * u * (4 + 3 * x * y),
    y + 3 * x * u ^ 2 * z + 3 * x * y ^ 2 * (4 + 3 * x * y),
    2 * x - 3 * x ^ 2 * y - x ^ 3 * z]

noncomputable def polynomialMap (v : Point) : Point := fun i => eval v (components i)

theorem jacobian_determinant :
    Matrix.det (Matrix.of fun i j => pderiv j (components i)) = (-2 : Poly) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, components, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, map_add, pderiv_mul, pderiv_pow, pderiv_X]
  have constant (j : Fin 3) (n : ℕ) [n.AtLeastTwo] :
      pderiv j (OfNat.ofNat n : Poly) = 0 := (pderiv j).map_natCast n
  norm_num [Pi.single_apply, constant]
  ring

theorem three_preimages :
    let a : Point := ![0, 0, -1/4]
    let b : Point := ![1, -3/2, 13/2]
    let c : Point := ![-1, 3/2, 13/2]
    let target : Point := ![-1/4, 0, 0]
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      polynomialMap a = target ∧ polynomialMap b = target ∧ polynomialMap c = target := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro h; have := congrFun h 0; norm_num at this)
    | (funext i; fin_cases i <;> norm_num [polynomialMap, components])

theorem not_injective : ¬Function.Injective polynomialMap := by
  obtain ⟨hne, _, _, ha, hb, _⟩ := three_preimages
  exact fun hinj => hne (hinj (ha.trans hb.symm))

end MathTraverse.JacobianCounterexample
