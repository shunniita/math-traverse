module

public import ConstructiblePoints
public import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section
namespace MathTraverse.Transcendence

open ConstructiblePoints

theorem pi_transcendental_over_rationals : Transcendental ℚ Real.pi := by
  intro algebraic
  exact Real.transcendental_pi ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr algebraic)

theorem e_transcendental_over_rationals : Transcendental ℚ (Real.exp 1) := by
  intro algebraic
  have integerAlgebraic := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr algebraic
  have complexAlgebraic := integerAlgebraic.algHom (IsScalarTower.toAlgHom ℤ ℝ ℂ)
  change IsAlgebraic ℤ ((Real.exp 1 : ℝ) : ℂ) at complexAlgebraic
  exact Complex.transcendental_e (by simpa only [Complex.ofReal_exp, Complex.ofReal_one] using complexAlgebraic)

theorem cannot_square_unit_circle {known : List Point} (construction : Constructed known) {p q : Point}
    (hp : p ∈ known) (hq : q ∈ known) : squaredDistance p q ≠ Real.pi :=
  cannot_square_unit_circle_of_transcendental_pi pi_transcendental_over_rationals construction hp hq

end MathTraverse.Transcendence