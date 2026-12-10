module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathTraverse.SineLimit

open Filter
open scoped Topology

theorem limit_from_bounds
    (bounds : ∀ x : ℝ, 0 < x → x < Real.pi / 2 →
      Real.cos x ≤ Real.sin x / x ∧ Real.sin x / x ≤ 1) :
    Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, nearCos⟩ :=
    (Metric.continuousAt_iff.mp (Real.continuous_cos.continuousAt (x := (0 : ℝ)))) ε hε
  have hπ : 0 < Real.pi / 2 := div_pos Real.pi_pos (by norm_num)
  refine ⟨min δ (Real.pi / 2), lt_min hδ hπ, ?_⟩
  intro x hx hxNear
  have hne : x ≠ 0 := hx
  have hdist : |x| < min δ (Real.pi / 2) := by simpa [Real.dist_eq] using hxNear
  have hxδ : dist x 0 < δ := hxNear.trans_le (min_le_left _ _)
  have hcos := nearCos hxδ
  rw [Real.dist_eq, Real.cos_zero] at hcos
  have hsmall := hdist.trans_le (min_le_right _ _)
  have bound : Real.cos x ≤ Real.sin x / x ∧ Real.sin x / x ≤ 1 := by
    rcases lt_or_gt_of_ne hne with negative | positive
    · have hb := bounds (-x) (neg_pos.mpr negative) ((neg_le_abs x).trans_lt hsmall)
      simpa only [Real.cos_neg, Real.sin_neg, neg_div_neg_eq] using hb
    · exact bounds x positive ((le_abs_self x).trans_lt hsmall)
  change dist (Real.sin x / x) 1 < ε
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr bound.2)]
  have hl := (abs_lt.mp hcos).1
  linarith [bound.1]

theorem limit_from_arc_inequalities
    (bounds : ∀ x : ℝ, 0 < x → x < Real.pi / 2 →
      Real.sin x ≤ x ∧ x ≤ Real.tan x) :
    Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  apply limit_from_bounds
  intro x hx hπ
  obtain ⟨hs, ht⟩ := bounds x hx hπ
  have hhalf : 0 < Real.pi / 2 := div_pos Real.pi_pos (by norm_num)
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hπ⟩
  rw [Real.tan_eq_sin_div_cos] at ht
  have hmul := (le_div_iff₀ hc).mp ht
  exact ⟨(le_div_iff₀ hx).mpr (by simpa only [mul_comm] using hmul),
    (div_le_iff₀ hx).mpr (by simpa only [one_mul] using hs)⟩

end MathTraverse.SineLimit
