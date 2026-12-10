module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section
namespace MathTraverse.FunctionGraphs

open Filter Set
open scoped Topology

theorem vertical_line_test (s : Set (ℝ × ℝ)) :
    (∃ (D : Set ℝ) (f : ℝ → ℝ), s = {p | p.1 ∈ D ∧ p.2 = f p.1}) ↔
      ∀ x y z : ℝ, (x, y) ∈ s → (x, z) ∈ s → y = z := by
  classical
  constructor
  · rintro ⟨D, f, rfl⟩ x y z ⟨_, yf⟩ ⟨_, zf⟩
    exact yf.trans zf.symm
  · intro unique
    let D : Set ℝ := {x | ∃ y, (x, y) ∈ s}
    let f (x : ℝ) : ℝ := if available : x ∈ D then available.choose else 0
    refine ⟨D, f, ?_⟩
    ext p
    rcases p with ⟨x, y⟩
    change (x, y) ∈ s ↔ x ∈ D ∧ y = f x
    constructor
    · intro source
      have available : x ∈ D := ⟨y, source⟩
      refine ⟨available, ?_⟩
      dsimp only [f]
      rw [dite_eq_left available]
      exact unique x y _ source available.choose_spec
    · rintro ⟨available, rfl⟩
      dsimp only [f]
      rw [dite_eq_left available]
      exact available.choose_spec

theorem graph_translation (D : Set ℝ) (f : ℝ → ℝ) (p q x y : ℝ) :
    (∃ a ∈ D, x = a + p ∧ y = f a + q) ↔ x - p ∈ D ∧ y - q = f (x - p) := by
  constructor
  · rintro ⟨a, inside, rfl, rfl⟩
    simpa using inside
  · rintro ⟨inside, equation⟩
    exact ⟨x - p, inside, (sub_add_cancel x p).symm, (sub_eq_iff_eq_add.mp equation)⟩

theorem inverse_graph_reflection {f g : ℝ → ℝ} (inverse : Function.LeftInverse g f)
    (x : ℝ) {y : ℝ} (inRange : y ∈ range f) : g y = x ↔ f x = y := by
  obtain ⟨a, rfl⟩ := inRange
  rw [inverse a]
  exact ⟨fun eq => congrArg f eq.symm, fun eq => (inverse.injective eq).symm⟩

noncomputable def fractionalLinear (a b c d x : ℝ) : ℝ := (a * x + b) / (c * x + d)

theorem fractional_linear_translation {a b c d x : ℝ} (slope : c ≠ 0) (valid : c * x + d ≠ 0) :
    fractionalLinear a b c d x = a / c + (b - a * d / c) / (c * x + d) := by
  rw [fractionalLinear]
  generalize denominator : c * x + d = value at valid ⊢
  field_simp [slope, valid]
  rw [← denominator]
  ring

theorem fractional_linear_inverse {a b c d x : ℝ} (det : a * d - b * c ≠ 0) (valid : c * x + d ≠ 0) :
    -c * fractionalLinear a b c d x + a ≠ 0 ∧
      fractionalLinear d (-b) (-c) a (fractionalLinear a b c d x) = x := by
  have denominator : -c * fractionalLinear a b c d x + a = (a * d - b * c) / (c * x + d) := by
    rw [fractionalLinear]
    field_simp [valid]
    ring
  have numerator : d * fractionalLinear a b c d x - b = (a * d - b * c) * x / (c * x + d) := by
    rw [fractionalLinear]
    generalize denominatorValue : c * x + d = value at valid ⊢
    field_simp [valid]
    rw [← denominatorValue]
    ring
  refine ⟨denominator ▸ div_ne_zero det valid, ?_⟩
  rw [fractionalLinear, ← sub_eq_add_neg, numerator, denominator]
  field_simp [det, valid]

theorem fractional_linear_horizontal_asymptote {F : Filter ℝ} {a b c d : ℝ} (nonzero : c ≠ 0)
    (inverseSmall : Tendsto (fun x : ℝ => x⁻¹) F (𝓝 0)) (awayFromZero : ∀ᶠ x in F, x ≠ 0) :
    Tendsto (fractionalLinear a b c d) F (𝓝 (a / c)) := by
  have numerator : Tendsto (fun x : ℝ => a + b * x⁻¹) F (𝓝 a) := by
    simpa using (inverseSmall.const_mul b).const_add a
  have denominator : Tendsto (fun x : ℝ => c + d * x⁻¹) F (𝓝 c) := by
    simpa using (inverseSmall.const_mul d).const_add c
  apply (numerator.div denominator nonzero).congr'
  filter_upwards [awayFromZero] with x hx
  have top : a + b * x⁻¹ = (a * x + b) / x := by field_simp [hx]
  have bottom : c + d * x⁻¹ = (c * x + d) / x := by field_simp [hx]
  change (a + b * x⁻¹) / (c + d * x⁻¹) = fractionalLinear a b c d x
  rw [top, bottom, div_div_div_cancel_right₀ hx, fractionalLinear]

theorem square_root_equation (x : ℝ) : (0 ≤ x ∧ Real.sqrt (x + 2) = x) ↔ x = 2 := by
  constructor
  · rintro ⟨nonneg, equation⟩
    have squares : x ^ 2 = x + 2 := by
      exact (congrArg (fun y : ℝ => y ^ 2) equation.symm).trans (Real.sq_sqrt (by linarith))
    have roots : (x - 2) * (x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp roots with root | root <;> linarith
  · rintro rfl
    refine ⟨by norm_num, ?_⟩
    rw [show (2 : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end MathTraverse.FunctionGraphs
