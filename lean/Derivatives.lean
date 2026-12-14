module

public import FunctionLimits
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Topology.Order.Rolle

@[expose] public section

namespace MathTraverse.Derivatives

open Set MathTraverse.Limits
open scoped Topology

theorem derivative_iff_difference_quotient {f : ℝ → ℝ} {a v : ℝ} :
    HasDerivAt f v a ↔ FunctionLimit univ (fun x => (f x - f a) / (x - a)) a v := by
  rw [functionLimit_iff_tendsto, ← compl_eq_univ_sdiff, hasDerivAt_iff_tendsto_slope, slope_fun_def_field]

theorem derivative_implies_continuity {f : ℝ → ℝ} {a v : ℝ} (derivative : HasDerivAt f v a) :
    ContinuousAt f a := derivative.continuousAt

theorem derivative_of_natural_power (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
  change HasDerivAt ((id : ℝ → ℝ) ^ n) ((n : ℝ) * x ^ (n - 1)) x
  simpa only [id_eq, mul_one] using (hasDerivAt_id x).pow n

theorem local_maximum_derivative_zero {f : ℝ → ℝ} {a v : ℝ} (maximum : IsLocalMax f a)
    (derivative : HasDerivAt f v a) : v = 0 := maximum.hasDerivAt_eq_zero derivative

theorem local_minimum_derivative_zero {f : ℝ → ℝ} {a v : ℝ} (minimum : IsLocalMin f a)
    (derivative : HasDerivAt f v a) : v = 0 := minimum.hasDerivAt_eq_zero derivative

theorem rolle_theorem {f f' : ℝ → ℝ} {a b : ℝ} (ordered : a < b) (continuous : ContinuousOn f (Icc a b))
    (equal : f a = f b) (derivative : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Ioo a b, f' c = 0 := by
  obtain ⟨c, inside, extremum⟩ := exists_isLocalExtr_Ioo ordered continuous equal
  exact ⟨c, inside, extremum.hasDerivAt_eq_zero (derivative c inside)⟩

theorem mean_value_theorem {f f' : ℝ → ℝ} {a b : ℝ} (ordered : a < b)
    (continuous : ContinuousOn f (Icc a b)) (derivative : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Ioo a b, f' c = (f b - f a) / (b - a) := by
  let slope := (f b - f a) / (b - a)
  let g (x : ℝ) := f x - slope * (x - a)
  have gCont : ContinuousOn g (Icc a b) :=
    continuous.sub ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)
  have gEnds : g a = g b := by
    unfold g
    rw [sub_self, mul_zero, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr ordered.ne')]
    ring
  have gDeriv (x : ℝ) (inside : x ∈ Ioo a b) : HasDerivAt g (f' x - slope) x := by
    have affine : HasDerivAt (fun t : ℝ => slope * (t - a)) slope x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).sub_const a).const_mul slope
    exact (derivative x inside).sub affine
  obtain ⟨c, inside, zero⟩ := rolle_theorem ordered gCont gEnds gDeriv
  exact ⟨c, inside, sub_eq_zero.mp zero⟩

theorem constant_of_derivative_zero {f : ℝ → ℝ} (derivative : ∀ x, HasDerivAt f 0 x) (x y : ℝ) :
    f x = f y := by
  have continuous : Continuous f := continuous_iff_continuousAt.mpr fun z => (derivative z).continuousAt
  have ordered {a b : ℝ} (order : a < b) : f a = f b := by
    obtain ⟨_, _, slope⟩ := mean_value_theorem order continuous.continuousOn (fun t _ => derivative t)
    have eq := (div_eq_zero_iff.mp slope.symm).resolve_right (sub_ne_zero.mpr order.ne')
    exact (sub_eq_zero.mp eq).symm
  rcases lt_trichotomy x y with lt | rfl | gt
  · exact ordered lt
  · rfl
  · exact (ordered gt).symm

private theorem mean_value_on_subinterval {f f' : ℝ → ℝ} {a b x y : ℝ}
    (continuous : ContinuousOn f (Icc a b)) (derivative : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ordered : x < y) :
    ∃ c ∈ Ioo a b, f' c = (f y - f x) / (y - x) := by
  have inner : Ioo x y ⊆ Ioo a b := fun _ h => ⟨hx.1.trans_lt h.1, h.2.trans_le hy.2⟩
  have outer : Icc x y ⊆ Icc a b := fun _ h => ⟨hx.1.trans h.1, h.2.trans hy.2⟩
  obtain ⟨c, hc, value⟩ := mean_value_theorem ordered (continuous.mono outer) (fun t ht => derivative t (inner ht))
  exact ⟨c, inner hc, value⟩

theorem strictly_increasing_of_positive_derivative {f f' : ℝ → ℝ} {a b : ℝ}
    (continuous : ContinuousOn f (Icc a b)) (derivative : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (positive : ∀ x ∈ Ioo a b, 0 < f' x) : StrictMonoOn f (Icc a b) := by
  intro x hx y hy ordered
  obtain ⟨c, hc, value⟩ := mean_value_on_subinterval continuous derivative hx hy ordered
  have slope := value ▸ positive c hc
  have difference := (lt_div_iff₀ (sub_pos.mpr ordered)).mp slope
  exact sub_pos.mp (by simpa only [zero_mul] using difference)

theorem derivative_bound_gives_lipschitz {f f' : ℝ → ℝ} {a b L : ℝ}
    (continuous : ContinuousOn f (Icc a b)) (derivative : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (bound : ∀ t ∈ Ioo a b, |f' t| ≤ L) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f y - f x| ≤ L * |y - x| := by
  have forward {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (ordered : u < v) :
      |f v - f u| ≤ L * |v - u| := by
    obtain ⟨c, hc, value⟩ := mean_value_on_subinterval continuous derivative hu hv ordered
    rw [← (eq_div_iff (sub_ne_zero.mpr ordered.ne')).mp value, abs_mul]
    exact mul_le_mul_of_nonneg_right (bound c hc) (abs_nonneg _)
  rcases lt_trichotomy x y with lt | rfl | gt
  · exact forward hx hy lt
  · simp
  · simpa only [abs_sub_comm] using forward hy hx gt

end MathTraverse.Derivatives
