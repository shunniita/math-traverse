module

public import MultivariableCalculus
public import OrthogonalGeometry
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section
namespace MathTraverse.VectorCalculus

open MeasureTheory Set
open scoped BigOperators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem steepest_direction {g : V} (nonzero : g ≠ 0) :
    (∀ u : V, ‖u‖ = 1 → inner ℝ g u ≤ ‖g‖) ∧
      ∃ u : V, ‖u‖ = 1 ∧ inner ℝ g u = ‖g‖ := by
  refine ⟨fun u hu => ?_, ‖g‖⁻¹ • g, ?_, ?_⟩
  · have bound := real_inner_le_norm g u
    rwa [hu, mul_one] at bound
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr nonzero)]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr nonzero), one_mul]

theorem directional_derivative_from_gradient [CompleteSpace V] {f : V → ℝ} {p g : V}
    (gradient : HasGradientAt f g p) (u : V) :
    HasDerivAt (fun t : ℝ => f (t • u + p)) (inner ℝ g u) 0 := by
  have tangent : HasDerivAt (fun t : ℝ => t • u + p) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).add_const p
  have gradientAtPath : HasGradientAt f g ((0 : ℝ) • u + p) := by simpa using gradient
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    gradientAtPath.hasFDerivAt.comp_hasDerivAt 0 tangent

theorem curl_of_gradient_components_zero {f : (Fin 3 → ℝ) → ℝ}
    {df : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ}
    {H : (Fin 3 → ℝ) →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] ℝ)}
    (first : ∀ x, HasFDerivAt f (df x) x) (second : HasFDerivAt df H p) :
    H (Pi.single 1 1) (Pi.single 2 1) - H (Pi.single 2 1) (Pi.single 1 1) = 0 ∧
      H (Pi.single 2 1) (Pi.single 0 1) - H (Pi.single 0 1) (Pi.single 2 1) = 0 ∧
      H (Pi.single 0 1) (Pi.single 1 1) - H (Pi.single 1 1) (Pi.single 0 1) = 0 :=
  ⟨sub_eq_zero.mpr (second_derivative_symmetric first second _ _),
    sub_eq_zero.mpr (second_derivative_symmetric first second _ _),
    sub_eq_zero.mpr (second_derivative_symmetric first second _ _)⟩

theorem divergence_of_curl_zero {F : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {DF : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    {H : (Fin 3 → ℝ) →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))}
    (first : ∀ x, HasFDerivAt F (DF x) x) (second : HasFDerivAt DF H p) :
    let e : Fin 3 → Fin 3 → ℝ := fun i => Pi.single i 1
    (H (e 0) (e 1) 2 - H (e 0) (e 2) 1) + (H (e 1) (e 2) 0 - H (e 1) (e 0) 2) +
      (H (e 2) (e 0) 1 - H (e 2) (e 1) 0) = 0 := by
  dsimp only
  have symmetric := second_derivative_symmetric first second
  rw [congrFun (symmetric (Pi.single 0 1) (Pi.single 1 1)) 2,
    congrFun (symmetric (Pi.single 0 1) (Pi.single 2 1)) 1,
    congrFun (symmetric (Pi.single 1 1) (Pi.single 2 1)) 0]
  ring

theorem line_integral_of_differential {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {potential : W → ℝ} {field : W → W →L[ℝ] ℝ} {path velocity : ℝ → W} {a b : ℝ}
    (gradient : ∀ t ∈ uIcc a b, HasFDerivAt potential (field (path t)) (path t))
    (tangent : ∀ t ∈ uIcc a b, HasDerivAt path (velocity t) t)
    (integrable : IntervalIntegrable (fun t => field (path t) (velocity t)) volume a b) :
    (∫ t in a..b, field (path t) (velocity t)) = potential (path b) - potential (path a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t inside => (gradient t inside).comp_hasDerivAt t (tangent t inside))
    integrable

theorem green_theorem_rectangle (P Q : ℝ × ℝ → ℝ) (DP DQ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    {a b : ℝ × ℝ} (ordered : a ≤ b) (pc : ContinuousOn P (Icc a b)) (qc : ContinuousOn Q (Icc a b))
    (pd : ∀ x ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2, HasFDerivAt P (DP x) x)
    (qd : ∀ x ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2, HasFDerivAt Q (DQ x) x)
    (integrable : IntegrableOn (fun x => DQ x (1, 0) - DP x (0, 1)) (Icc a b)) :
    (∫ x in Icc a b, DQ x (1, 0) - DP x (0, 1)) =
      (∫ u in a.1..b.1, P (u, a.2)) + (∫ v in a.2..b.2, Q (b.1, v)) -
        (∫ u in a.1..b.1, P (u, b.2)) - (∫ v in a.2..b.2, Q (a.1, v)) := by
  have theoremForDivergence := integral_divergence_prod_Icc_of_hasFDerivAt_of_le Q (fun x => -P x)
    DQ (fun x => -DP x) a b ordered qc pc.neg qd (fun x hx => (pd x hx).neg)
    (by simpa only [neg_apply, sub_eq_add_neg] using integrable)
  simp only [neg_apply, ← sub_eq_add_neg, intervalIntegral.integral_neg] at theoremForDivergence
  rw [theoremForDivergence]
  ring

theorem gauss_divergence_box {a b : Fin 3 → ℝ} (ordered : a ≤ b)
    (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (DF : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    (continuous : ContinuousOn F (Icc a b))
    (differentiable : ∀ x ∈ Set.pi univ (fun i => Ioo (a i) (b i)), HasFDerivAt F (DF x) x)
    (integrable : IntegrableOn (fun x => ∑ i, DF x (Pi.single i 1) i) (Icc a b)) :
    (∫ x in Icc a b, ∑ i, DF x (Pi.single i 1) i) =
      ∑ i : Fin 3,
        ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (b i) y) i) -
          ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F (i.insertNth (a i) y) i) :=
  integral_divergence_of_hasFDerivAt_off_countable a b ordered F DF ∅ countable_empty continuous
    (fun x hx => differentiable x hx.1) integrable

end MathTraverse.VectorCalculus
