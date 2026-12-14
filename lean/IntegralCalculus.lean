module

public import TrigDerivatives
public import Derivatives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

namespace MathTraverse.IntegralCalculus

open Set Finset MeasureTheory MathTraverse.TrigDerivatives
open scoped Topology

theorem darboux_criterion {ι : Type} [Nonempty ι] {lower upper : ι → ℝ}
    (cross : ∀ p q, lower p ≤ upper q)
    (refine_both : ∀ p q, ∃ r, lower p ≤ lower r ∧ upper r ≤ upper q) :
    sSup (range lower) = sInf (range upper) ↔ ∀ ε > 0, ∃ p, upper p - lower p < ε := by
  let reference := Classical.choice (inferInstance : Nonempty ι)
  have top : BddAbove (range lower) := ⟨upper reference, fun _ ⟨p, eq⟩ => eq ▸ cross p reference⟩
  have bottom : BddBelow (range upper) := ⟨lower reference, fun _ ⟨q, eq⟩ => eq ▸ cross reference q⟩
  have order : sSup (range lower) ≤ sInf (range upper) :=
    le_csInf (range_nonempty upper) fun _ ⟨q, eq⟩ =>
      eq ▸ csSup_le (range_nonempty lower) (fun _ ⟨p, e⟩ => e ▸ cross p q)
  constructor
  · intro equal ε ε₀
    have nearBelow : sSup (range lower) - ε / 2 < sSup (range lower) := by linarith
    have nearAbove : sInf (range upper) < sInf (range upper) + ε / 2 := by linarith
    obtain ⟨_, ⟨p, rfl⟩, below⟩ := exists_lt_of_lt_csSup (range_nonempty lower) nearBelow
    obtain ⟨_, ⟨q, rfl⟩, above⟩ := exists_lt_of_csInf_lt (range_nonempty upper) nearAbove
    obtain ⟨r, lo, hi⟩ := refine_both p q
    exact ⟨r, by linarith⟩
  · intro approximate
    apply le_antisymm order
    by_contra! strict
    have positive : 0 < sInf (range upper) - sSup (range lower) := sub_pos.mpr strict
    obtain ⟨p, hp⟩ := approximate _ positive
    have lo := le_csSup top (mem_range_self p)
    have hi := csInf_le bottom (mem_range_self p)
    linarith

theorem continuous_on_interval_integrable {f : ℝ → ℝ} {a b : ℝ} (ordered : a ≤ b)
    (continuous : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rwa [Set.uIcc_of_le ordered]

structure Partition (a b : ℝ) where
  count : ℕ
  point : ℕ → ℝ
  monotone : Monotone point
  first : point 0 = a
  last : point count = b

def Partition.width {a b : ℝ} (p : Partition a b) (i : ℕ) : ℝ := p.point (i + 1) - p.point i

noncomputable def taggedSum {a b : ℝ} (f : ℝ → ℝ) (p : Partition a b) (tag : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range p.count, f (tag i) * p.width i

private theorem partition_width_sum {a b : ℝ} (p : Partition a b) :
    ∑ i ∈ range p.count, p.width i = b - a := by
  have partialWidths (n : ℕ) : ∑ i ∈ range n, p.width i = p.point n - p.point 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Partition.width]; ring
  rw [partialWidths, p.last, p.first]

private theorem partition_slice_bounds {a b : ℝ} (p : Partition a b) {i : ℕ} (valid : i < p.count) :
    Icc (p.point i) (p.point (i + 1)) ⊆ Icc a b := fun _ hx =>
  ⟨p.first ▸ (p.monotone (Nat.zero_le i)).trans hx.1,
    p.last ▸ hx.2.trans (p.monotone (Nat.succ_le_of_lt valid))⟩

private theorem partition_integral_sum {f : ℝ → ℝ} {a b : ℝ} (continuous : ContinuousOn f (Icc a b))
    (p : Partition a b) :
    ∑ i ∈ range p.count, (∫ x in p.point i..p.point (i + 1), f x) = ∫ x in a..b, f x := by
  have sum := intervalIntegral.sum_integral_adjacent_intervals (a := p.point) (fun i valid =>
    continuous_on_interval_integrable (p.monotone (Nat.le_succ i)) (continuous.mono (partition_slice_bounds p valid)))
  rwa [p.first, p.last] at sum

theorem partition_with_small_intervals {a b δ : ℝ} (ordered : a ≤ b) (positive : 0 < δ) :
    ∃ p : Partition a b, ∀ i < p.count, p.width i < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have n₀ : (0 : ℝ) < n := (div_nonneg (sub_nonneg.mpr ordered) positive.le).trans_lt hn
  let length := (b - a) / (n : ℝ)
  let point (i : ℕ) := a + (i : ℝ) * length
  have mono : Monotone point := fun _ _ le =>
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (div_nonneg (sub_nonneg.mpr ordered) n₀.le)) a
  have first : point 0 = a := by simp [point]
  have last : point n = b := by
    simp only [point, length, mul_comm (n : ℝ) _, div_mul_cancel₀ _ n₀.ne']
    ring
  refine ⟨⟨n, point, mono, first, last⟩, fun i _ => ?_⟩
  have width : point (i + 1) - point i = length := by simp only [point, Nat.cast_succ]; ring
  change point (i + 1) - point i < δ
  rw [width]
  exact (div_lt_iff₀ n₀).mpr (by simpa only [mul_comm] using (div_lt_iff₀ positive).mp hn)

theorem tagged_sums_approximate_continuous_integral {f : ℝ → ℝ} {a b : ℝ}
    (continuous : ContinuousOn f (Icc a b)) {ε : ℝ} (positive : 0 < ε) :
    ∃ δ > 0, ∀ (p : Partition a b) (tag : ℕ → ℝ),
      (∀ i < p.count, p.width i < δ) →
      (∀ i < p.count, tag i ∈ Icc (p.point i) (p.point (i + 1))) →
      |(∫ x in a..b, f x) - taggedSum f p tag| ≤ ε * (b - a) := by
  obtain ⟨δ, δ₀, near⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous continuous) ε positive
  refine ⟨δ, δ₀, fun p tag mesh tagged => ?_⟩
  have sliceIntegral (i : ℕ) (valid : i < p.count) : IntervalIntegrable f volume (p.point i) (p.point (i + 1)) :=
    continuous_on_interval_integrable (p.monotone (Nat.le_succ i)) (continuous.mono (partition_slice_bounds p valid))
  have pieces := partition_integral_sum continuous p
  have bounds (i : ℕ) (valid : i < p.count) :
      (f (tag i) - ε) * p.width i ≤ (∫ x in p.point i..p.point (i + 1), f x) ∧
      (∫ x in p.point i..p.point (i + 1), f x) ≤ (f (tag i) + ε) * p.width i := by
    have onSlice (x : ℝ) (inside : x ∈ Icc (p.point i) (p.point (i + 1))) : |f x - f (tag i)| < ε := by
      have tagInside := tagged i valid
      have width : |x - tag i| ≤ p.width i := abs_le.mpr
        ⟨by unfold Partition.width; linarith [inside.1, tagInside.2],
          by unfold Partition.width; linarith [inside.2, tagInside.1]⟩
      have h := near x (partition_slice_bounds p valid inside) (tag i) (partition_slice_bounds p valid tagInside)
      simpa only [Real.dist_eq] using h (by simpa only [Real.dist_eq] using width.trans_lt (mesh i valid))
    have order := p.monotone (Nat.le_succ i)
    have lower := intervalIntegral.integral_mono_on order (intervalIntegrable_const (c := f (tag i) - ε))
      (sliceIntegral i valid) (fun x hx => by linarith [(abs_lt.mp (onSlice x hx)).1])
    have upper := intervalIntegral.integral_mono_on order (sliceIntegral i valid)
      (intervalIntegrable_const (c := f (tag i) + ε)) (fun x hx => by linarith [(abs_lt.mp (onSlice x hx)).2])
    exact ⟨by simpa only [intervalIntegral.integral_const, smul_eq_mul, Partition.width, mul_comm] using lower,
      by simpa only [intervalIntegral.integral_const, smul_eq_mul, Partition.width, mul_comm] using upper⟩
  have lower := sum_le_sum (s := range p.count) (fun i hi => (bounds i (mem_range.mp hi)).1)
  have upper := sum_le_sum (s := range p.count) (fun i hi => (bounds i (mem_range.mp hi)).2)
  simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    partition_width_sum, ← taggedSum.eq_def, pieces] at lower upper
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def lowerSum {a b : ℝ} (f : ℝ → ℝ) (p : Partition a b) : ℝ :=
  ∑ i ∈ range p.count, sInf (f '' Icc (p.point i) (p.point (i + 1))) * p.width i

noncomputable def upperSum {a b : ℝ} (f : ℝ → ℝ) (p : Partition a b) : ℝ :=
  ∑ i ∈ range p.count, sSup (f '' Icc (p.point i) (p.point (i + 1))) * p.width i

private theorem extremal_tags {f : ℝ → ℝ} {a b : ℝ} (continuous : ContinuousOn f (Icc a b))
    (p : Partition a b) :
    ∃ lower upper : ℕ → ℝ, ∀ i < p.count,
      let slice := Icc (p.point i) (p.point (i + 1))
      lower i ∈ slice ∧ upper i ∈ slice ∧ ∀ x ∈ slice, f (lower i) ≤ f x ∧ f x ≤ f (upper i) := by
  have tags (i : ℕ) : ∃ (lo hi : ℝ), ∀ valid : i < p.count,
      let slice := Icc (p.point i) (p.point (i + 1))
      lo ∈ slice ∧ hi ∈ slice ∧ ∀ x ∈ slice, f lo ≤ f x ∧ f x ≤ f hi := by
    by_cases valid : i < p.count
    · obtain ⟨⟨lo, loIn, le⟩, ⟨hi, hiIn, ge⟩⟩ := Limits.continuous_on_closed_interval_has_extrema
        (p.monotone (Nat.le_succ i)) (continuous.mono (partition_slice_bounds p valid))
      exact ⟨lo, hi, fun _ => ⟨loIn, hiIn, fun x inside => ⟨le x inside, ge x inside⟩⟩⟩
    · exact ⟨a, b, fun h => (valid h).elim⟩
  choose lower upper property using tags
  exact ⟨lower, upper, property⟩

private theorem darboux_tag_equations {f : ℝ → ℝ} {a b : ℝ} {p : Partition a b} {lo hi : ℕ → ℝ}
    (tags : ∀ i < p.count,
      let slice := Icc (p.point i) (p.point (i + 1))
      lo i ∈ slice ∧ hi i ∈ slice ∧ ∀ x ∈ slice, f (lo i) ≤ f x ∧ f x ≤ f (hi i)) :
    lowerSum f p = taggedSum f p lo ∧ upperSum f p = taggedSum f p hi := by
  constructor
  · apply sum_congr rfl
    intro i hiMem
    obtain ⟨inSlice, _, order⟩ := tags i (mem_range.mp hiMem)
    have member : f (lo i) ∈ f '' Icc (p.point i) (p.point (i + 1)) := ⟨_, inSlice, rfl⟩
    have glb : IsGLB (f '' Icc (p.point i) (p.point (i + 1))) (f (lo i)) :=
      ⟨fun _ ⟨x, inside, eq⟩ => eq ▸ (order x inside).1, fun _ bound => bound member⟩
    rw [glb.sInf_eq]
  · apply sum_congr rfl
    intro i hiMem
    obtain ⟨_, inSlice, order⟩ := tags i (mem_range.mp hiMem)
    have member : f (hi i) ∈ f '' Icc (p.point i) (p.point (i + 1)) := ⟨_, inSlice, rfl⟩
    have lub : IsLUB (f '' Icc (p.point i) (p.point (i + 1))) (f (hi i)) :=
      ⟨fun _ ⟨x, inside, eq⟩ => eq ▸ (order x inside).2, fun _ bound => bound member⟩
    rw [lub.sSup_eq]

private theorem darboux_bounds {f : ℝ → ℝ} {a b : ℝ} (continuous : ContinuousOn f (Icc a b))
    (p : Partition a b) : lowerSum f p ≤ (∫ x in a..b, f x) ∧ (∫ x in a..b, f x) ≤ upperSum f p := by
  obtain ⟨lo, hi, tags⟩ := extremal_tags continuous p
  rw [(darboux_tag_equations tags).1, (darboux_tag_equations tags).2, ← partition_integral_sum continuous p]
  have comparison (i : ℕ) (valid : i < p.count) :
      f (lo i) * p.width i ≤ (∫ x in p.point i..p.point (i + 1), f x) ∧
      (∫ x in p.point i..p.point (i + 1), f x) ≤ f (hi i) * p.width i := by
    have order := p.monotone (Nat.le_succ i)
    have integrable := continuous_on_interval_integrable order (continuous.mono (partition_slice_bounds p valid))
    have lower := intervalIntegral.integral_mono_on order (intervalIntegrable_const (c := f (lo i))) integrable
      (fun t ht => ((tags i valid).2.2 t ht).1)
    have upper := intervalIntegral.integral_mono_on order integrable (intervalIntegrable_const (c := f (hi i)))
      (fun t ht => ((tags i valid).2.2 t ht).2)
    exact ⟨by simpa only [intervalIntegral.integral_const, smul_eq_mul, Partition.width, mul_comm] using lower,
      by simpa only [intervalIntegral.integral_const, smul_eq_mul, Partition.width, mul_comm] using upper⟩
  exact ⟨sum_le_sum (fun i hi => (comparison i (mem_range.mp hi)).1),
    sum_le_sum (fun i hi => (comparison i (mem_range.mp hi)).2)⟩

theorem darboux_integrals_eq_continuous_integral {f : ℝ → ℝ} {a b : ℝ} (ordered : a ≤ b)
    (continuous : ContinuousOn f (Icc a b)) :
    sSup (range (lowerSum f : Partition a b → ℝ)) = (∫ x in a..b, f x) ∧
      sInf (range (upperSum f : Partition a b → ℝ)) = (∫ x in a..b, f x) := by
  let integral := ∫ x in a..b, f x
  obtain ⟨p₀, _⟩ := partition_with_small_intervals ordered (δ := 1) (by norm_num)
  have lowerNonempty : (range (lowerSum f : Partition a b → ℝ)).Nonempty := ⟨_, mem_range_self p₀⟩
  have upperNonempty : (range (upperSum f : Partition a b → ℝ)).Nonempty := ⟨_, mem_range_self p₀⟩
  have lower : sSup (range (lowerSum f : Partition a b → ℝ)) ≤ integral :=
    csSup_le lowerNonempty fun _ ⟨p, eq⟩ => eq ▸ (darboux_bounds continuous p).1
  have upper : integral ≤ sInf (range (upperSum f : Partition a b → ℝ)) :=
    le_csInf upperNonempty fun _ ⟨p, eq⟩ => eq ▸ (darboux_bounds continuous p).2
  have lowerBdd : BddAbove (range (lowerSum f : Partition a b → ℝ)) :=
    ⟨integral, fun _ ⟨p, eq⟩ => eq ▸ (darboux_bounds continuous p).1⟩
  have upperBdd : BddBelow (range (upperSum f : Partition a b → ℝ)) :=
    ⟨integral, fun _ ⟨p, eq⟩ => eq ▸ (darboux_bounds continuous p).2⟩
  have same : sInf (range (upperSum f : Partition a b → ℝ)) ≤ sSup (range (lowerSum f : Partition a b → ℝ)) := by
    by_contra! strict
    let gap := sInf (range (upperSum f : Partition a b → ℝ)) - sSup (range (lowerSum f : Partition a b → ℝ))
    let ε := gap / (2 * (b - a + 1))
    have ε₀ : 0 < ε := div_pos (sub_pos.mpr strict) (by linarith)
    obtain ⟨δ, δ₀, near⟩ := tagged_sums_approximate_continuous_integral continuous ε₀
    obtain ⟨p, mesh⟩ := partition_with_small_intervals ordered δ₀
    obtain ⟨lo, hi, tags⟩ := extremal_tags continuous p
    have closeLo := near p lo mesh (fun i h => (tags i h).1)
    have closeHi := near p hi mesh (fun i h => (tags i h).2.1)
    obtain ⟨loEq, hiEq⟩ := darboux_tag_equations tags
    rw [← loEq] at closeLo
    rw [← hiEq] at closeHi
    have boundedLo := le_csSup lowerBdd (mem_range_self p)
    have boundedHi := csInf_le upperBdd (mem_range_self p)
    have scale : ε * (2 * (b - a + 1)) = gap := div_mul_cancel₀ _ (by linarith)
    dsimp only [gap] at scale
    nlinarith only [(abs_le.mp closeLo).2, (abs_le.mp closeHi).1, ε₀, boundedLo, boundedHi, scale]
  exact ⟨le_antisymm lower (upper.trans same), le_antisymm (same.trans lower) upper⟩

theorem continuous_integral_mean_value {f : ℝ → ℝ} {a b : ℝ} (ordered : a ≤ b)
    (continuous : ContinuousOn f (Icc a b)) : ∃ c ∈ Icc a b, (∫ x in a..b, f x) = f c * (b - a) := by
  rcases ordered.lt_or_eq with positive | rfl
  · obtain ⟨⟨lo, loIn, minimum⟩, ⟨hi, hiIn, maximum⟩⟩ :=
      Limits.continuous_on_closed_interval_has_extrema positive.le continuous
    have integrable := continuous_on_interval_integrable positive.le continuous
    have lower := intervalIntegral.integral_mono_on positive.le (intervalIntegrable_const (c := f lo)) integrable minimum
    have upper := intervalIntegral.integral_mono_on positive.le integrable (intervalIntegrable_const (c := f hi)) maximum
    rw [intervalIntegral.integral_const, smul_eq_mul] at lower upper
    let average := (∫ x in a..b, f x) / (b - a)
    have loAvg : f lo ≤ average := (le_div_iff₀ (sub_pos.mpr positive)).mpr (by simpa only [mul_comm] using lower)
    have avgHi : average ≤ f hi := (div_le_iff₀ (sub_pos.mpr positive)).mpr (by simpa only [mul_comm] using upper)
    have existsPoint : ∃ c ∈ Icc a b, f c = average := by
      rcases le_total lo hi with order | order
      · have sub : Icc lo hi ⊆ Icc a b := fun _ h => ⟨loIn.1.trans h.1, h.2.trans hiIn.2⟩
        obtain ⟨c, hc, eq⟩ := Limits.intermediate_value_on_closed_interval order (continuous.mono sub) loAvg avgHi
        exact ⟨c, sub hc, eq⟩
      · have sub : Icc hi lo ⊆ Icc a b := fun _ h => ⟨hiIn.1.trans h.1, h.2.trans loIn.2⟩
        obtain ⟨c, hc, eq⟩ := Limits.intermediate_value_on_closed_interval order (continuous.mono sub).neg
          (neg_le_neg avgHi) (neg_le_neg loAvg)
        exact ⟨c, sub hc, neg_injective eq⟩
    obtain ⟨c, hc, eq⟩ := existsPoint
    exact ⟨c, hc, ((eq_div_iff (sub_ne_zero.mpr positive.ne')).mp eq).symm⟩
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, by simp⟩

theorem derivative_of_integral {f : ℝ → ℝ} {a b x : ℝ}
    (continuous : ContinuousOn f (Icc a b)) (inside : x ∈ Ioo a b) :
    HasDerivAt (fun t => ∫ u in a..t, f u) (f x) x := by
  have interval : IntervalIntegrable f volume a x := continuous_on_interval_integrable inside.1.le
    (continuous.mono fun _ h => ⟨h.1, h.2.trans inside.2.le⟩)
  have localMeasurable := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
    (continuous.mono Ioo_subset_Icc_self) x inside
  have point := (continuous x (Ioo_subset_Icc_self inside)).continuousAt (Icc_mem_nhds inside.1 inside.2)
  exact intervalIntegral.integral_hasDerivAt_right interval localMeasurable point

theorem integral_of_derivative {f primitive : ℝ → ℝ} {a b : ℝ} (ordered : a ≤ b)
    (continuous : ContinuousOn f (Icc a b)) (antiderivative : ContinuousOn primitive (Icc a b))
    (derivative : ∀ x ∈ Ioo a b, HasDerivAt primitive (f x) x) :
    (∫ x in a..b, f x) = primitive b - primitive a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered antiderivative derivative
    (continuous_on_interval_integrable ordered continuous)

theorem antiderivatives_differ_by_constant {f g derivative : ℝ → ℝ} {a b : ℝ}
    (fCont : ContinuousOn f (Icc a b)) (gCont : ContinuousOn g (Icc a b))
    (fDeriv : ∀ x ∈ Ioo a b, HasDerivAt f (derivative x) x)
    (gDeriv : ∀ x ∈ Ioo a b, HasDerivAt g (derivative x) x) {x : ℝ} (member : x ∈ Icc a b) :
    f x - g x = f a - g a := by
  rcases member.1.lt_or_eq with greater | equal
  · have sub : Icc a x ⊆ Icc a b := fun _ h => ⟨h.1, h.2.trans member.2⟩
    have localDeriv (t : ℝ) (ht : t ∈ Ioo a x) : HasDerivAt (f - g) 0 t := by
      have ht' : t ∈ Ioo a b := ⟨ht.1, ht.2.trans_le member.2⟩
      simpa only [sub_self] using (fDeriv t ht').sub (gDeriv t ht')
    obtain ⟨_, _, zero⟩ := Derivatives.mean_value_theorem greater ((fCont.sub gCont).mono sub) localDeriv
    have h := (div_eq_zero_iff.mp zero.symm).resolve_right (sub_ne_zero.mpr greater.ne')
    exact sub_eq_zero.mp h
  · rw [← equal]

private theorem integral_cosine_square :
    (∫ x in -(Real.pi / 2)..(Real.pi / 2), Real.cos x ^ 2) = Real.pi / 2 := by
  let primitive (x : ℝ) := x / 2 + Real.sin (2 * x) / 4
  have derivative (x : ℝ) : HasDerivAt primitive (Real.cos x ^ 2) x := by
    have linear : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul 2
    have sine := (sine_hasDerivAt (2 * x)).comp x linear
    have deriv := ((hasDerivAt_id x).div_const 2).add (sine.div_const 4)
    change HasDerivAt primitive (1 / 2 + Real.cos (2 * x) * 2 / 4) x at deriv
    have halfAngle : 1 / 2 + Real.cos (2 * x) * 2 / 4 = Real.cos x ^ 2 := by
      rw [Real.cos_two_mul_eq_one_sub]
      nlinarith [Real.sin_sq_add_cos_sq x]
    rwa [halfAngle] at deriv
  have continuous : Continuous primitive := continuous_iff_continuousAt.mpr fun x => (derivative x).continuousAt
  rw [integral_of_derivative (f := fun x => Real.cos x ^ 2)
    (a := -(Real.pi / 2)) (b := Real.pi / 2) (by linarith [Real.pi_pos]) (Real.continuous_cos.pow 2).continuousOn
    continuous.continuousOn (fun x _ => derivative x)]
  unfold primitive
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, show 2 * -(Real.pi / 2) = -Real.pi by ring,
    Real.sin_neg, Real.sin_pi]
  ring

theorem circle_area_from_vertical_slices {r : ℝ} (radius : 0 ≤ r) :
    2 * (∫ x in -r..r, Real.sqrt (r ^ 2 - x ^ 2)) = ArcLength.geometricPi * r ^ 2 := by
  let height (x : ℝ) := Real.sqrt (r ^ 2 - x ^ 2)
  have heightCont : Continuous height := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have substitution := intervalIntegral.integral_comp_mul_deriv (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (f := fun t => r * Real.sin t) (f' := fun t => r * Real.cos t)
    (fun x _ => (sine_hasDerivAt x).const_mul r) (continuous_const.mul Real.continuous_cos).continuousOn heightCont
  simp only [Function.comp_apply, Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one] at substitution
  have integrands :
      EqOn (fun t => height (r * Real.sin t) * (r * Real.cos t)) (fun t => r ^ 2 * Real.cos t ^ 2)
        (uIcc (-(Real.pi / 2)) (Real.pi / 2)) := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
    intro t ht
    have cosine := Real.cos_nonneg_of_mem_Icc ht
    have equation : r ^ 2 - (r * Real.sin t) ^ 2 = (r * Real.cos t) ^ 2 := by
      have scaled := congrArg (fun z : ℝ => r ^ 2 * z) (Real.sin_sq_add_cos_sq t)
      nlinarith only [scaled]
    simp only [height]
    rw [equation, Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg radius cosine)]
    ring
  rw [intervalIntegral.integral_congr integrands, intervalIntegral.integral_const_mul, integral_cosine_square] at substitution
  change 2 * (∫ x in -r..r, height x) = ArcLength.geometricPi * r ^ 2
  rw [← substitution, ArcComparison.geometricPi_eq_realPi]
  ring

theorem prism_volume_from_slices (baseArea height : ℝ) :
    (∫ _ in (0 : ℝ)..height, baseArea) = baseArea * height := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

theorem pyramid_volume_from_slices (baseArea : ℝ) {height : ℝ} (positive : 0 < height) :
    (∫ x in (0 : ℝ)..height, baseArea * (x / height) ^ 2) = baseArea * height / 3 := by
  let primitive (x : ℝ) := x ^ 3 / 3
  have derivative (x : ℝ) : HasDerivAt primitive (x ^ 2) x := by
    have h := (Derivatives.derivative_of_natural_power 3 x).div_const (3 : ℝ)
    change HasDerivAt primitive ((3 : ℝ) * x ^ (3 - 1 : ℕ) / 3) x at h
    convert h using 1
    norm_num
  have integral : (∫ x in (0 : ℝ)..height, x ^ 2) = height ^ 3 / 3 := by
    rw [integral_of_derivative (f := fun x : ℝ => x ^ 2) (primitive := primitive) (a := 0) (b := height)
      positive.le (continuous_id.pow 2).continuousOn
      (continuous_iff_continuousAt.mpr fun x => (derivative x).continuousAt).continuousOn
      (fun x _ => derivative x)]
    norm_num [primitive]
  have integrand : (fun x : ℝ => baseArea * (x / height) ^ 2) =
      fun x => (baseArea / height ^ 2) * x ^ 2 := by
    funext x
    rw [div_pow]
    ring
  rw [integrand, intervalIntegral.integral_const_mul, integral]
  field_simp [positive.ne']

theorem sphere_volume_from_slices {r : ℝ} (radius : 0 ≤ r) :
    (∫ x in -r..r, ArcLength.geometricPi * Real.sqrt (r ^ 2 - x ^ 2) ^ 2) =
      (4 / 3) * ArcLength.geometricPi * r ^ 3 := by
  let π := ArcLength.geometricPi
  let f (x : ℝ) := π * (r ^ 2 - x ^ 2)
  let primitive (x : ℝ) := π * (r ^ 2 * x - x ^ 3 / 3)
  have order : -r ≤ r := by linarith
  have slices : Set.EqOn (fun x => π * Real.sqrt (r ^ 2 - x ^ 2) ^ 2) f (Set.uIcc (-r) r) := by
    rw [Set.uIcc_of_le order]
    intro x hx
    have bound := abs_le.mpr hx
    have squares : x ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg radius])
    change π * Real.sqrt (r ^ 2 - x ^ 2) ^ 2 = π * (r ^ 2 - x ^ 2)
    rw [Real.sq_sqrt (sub_nonneg.mpr squares)]
  have derivative (x : ℝ) : HasDerivAt primitive (f x) x := by
    have linear : HasDerivAt (fun t : ℝ => r ^ 2 * t) (r ^ 2) x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (r ^ 2)
    have cubic := (Derivatives.derivative_of_natural_power 3 x).div_const 3
    have derivative := (linear.sub cubic).const_mul π
    change HasDerivAt primitive (π * (r ^ 2 - (3 : ℝ) * x ^ (3 - 1 : ℕ) / 3)) x at derivative
    have algebra : π * (r ^ 2 - (3 : ℝ) * x ^ (3 - 1 : ℕ) / 3) = f x := by
      dsimp only [f]
      norm_num
    rwa [algebra] at derivative
  have cPrimitive : Continuous primitive := continuous_iff_continuousAt.mpr fun x => (derivative x).continuousAt
  have cF : Continuous f := continuous_const.mul (continuous_const.sub (continuous_id.pow 2))
  change (∫ x in -r..r, π * Real.sqrt (r ^ 2 - x ^ 2) ^ 2) = _
  rw [intervalIntegral.integral_congr slices,
    integral_of_derivative order cF.continuousOn cPrimitive.continuousOn (fun x _ => derivative x)]
  dsimp only [primitive, π]
  ring

end MathTraverse.IntegralCalculus
