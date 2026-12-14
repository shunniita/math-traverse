module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section
namespace MathTraverse.ProbabilityRecurrences

open Filter
open scoped BigOperators Topology

private theorem one_le_geometric_sum {r : ℝ} (nonnegative : 0 ≤ r) {N : ℕ} (nonempty : 0 < N) :
    1 ≤ ∑ k ∈ Finset.range N, r ^ k := by
  calc
    1 = r ^ 0 := (pow_zero r).symm
    _ ≤ _ := Finset.single_le_sum (fun k _ => pow_nonneg nonnegative k) (Finset.mem_range.mpr nonempty)

private theorem increments_of_ruin_recurrence {N : ℕ} {p : ℝ} (positive : 0 < p) {u : ℕ → ℝ}
    (law : ∀ i, 0 < i → i < N → u i = p * u (i + 1) + (1 - p) * u (i - 1))
    (k : ℕ) (inside : k < N) :
    u (k + 1) - u k = ((1 - p) / p) ^ k * (u 1 - u 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have recurrence := law (k + 1) (by omega) inside
    rw [Nat.add_sub_cancel] at recurrence
    calc
      _ = ((1 - p) / p) * (u (k + 1) - u k) := by
        field_simp [positive.ne']
        nlinarith only [recurrence]
      _ = _ := by rw [ih (by omega), pow_succ]; ring

theorem ruin_boundary_recurrence_solution {N : ℕ} {p : ℝ} (positive : 0 < p) (atMostOne : p ≤ 1)
    (nonempty : 0 < N) {u : ℕ → ℝ} (atZero : u 0 = 1) (atLimit : u N = 0)
    (law : ∀ i, 0 < i → i < N → u i = p * u (i + 1) + (1 - p) * u (i - 1))
    {i : ℕ} (inside : i ≤ N) :
    u i = 1 - (∑ k ∈ Finset.range i, ((1 - p) / p) ^ k) /
      (∑ k ∈ Finset.range N, ((1 - p) / p) ^ k) := by
  let r := (1 - p) / p
  let geom (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, r ^ k
  have difference (k : ℕ) (inside : k < N) : u (k + 1) - u k = r ^ k * (u 1 - u 0) :=
    increments_of_ruin_recurrence positive law k inside
  have expresses (k : ℕ) (inside : k ≤ N) : u k = u 0 + (u 1 - u 0) * geom k := by
    induction k with
    | zero => simp [geom]
    | succ k ih =>
      have step : geom (k + 1) = geom k + r ^ k := Finset.sum_range_succ _ _
      rw [step, mul_add, ← add_assoc, ← ih (by omega)]
      linarith only [difference k (by omega)]
  have rNonneg : 0 ≤ r := div_nonneg (sub_nonneg.mpr atMostOne) positive.le
  have lower : 1 ≤ geom N := one_le_geometric_sum rNonneg nonempty
  have sumNonzero : geom N ≠ 0 := (zero_lt_one.trans_le lower).ne'
  have boundary := expresses N le_rfl
  have scale : u 1 - u 0 = -(geom N)⁻¹ := by
    apply mul_right_cancel₀ sumNonzero
    rw [neg_mul, inv_mul_cancel₀ sumNonzero]
    linarith only [boundary, atLimit, atZero]
  rw [expresses i inside, scale, atZero]
  change _ = 1 - geom i / geom N
  rw [div_eq_mul_inv]
  ring

theorem ruin_unbiased_solution {N : ℕ} (nonempty : 0 < N) {u : ℕ → ℝ} (atZero : u 0 = 1) (atLimit : u N = 0)
    (law : ∀ i, 0 < i → i < N → u i = (1 / 2) * u (i + 1) + (1 - 1 / 2) * u (i - 1))
    {i : ℕ} (inside : i ≤ N) : u i = 1 - (i : ℝ) / N := by
  have formula := ruin_boundary_recurrence_solution (p := 1 / 2) (by norm_num) (by norm_num)
    nonempty atZero atLimit law inside
  norm_num at formula
  exact formula

theorem ruin_biased_solution {N : ℕ} {p : ℝ} (positive : 0 < p) (atMostOne : p ≤ 1) (biased : p ≠ 1 / 2)
    (nonempty : 0 < N) {u : ℕ → ℝ} (atZero : u 0 = 1) (atLimit : u N = 0)
    (law : ∀ i, 0 < i → i < N → u i = p * u (i + 1) + (1 - p) * u (i - 1))
    {i : ℕ} (inside : i ≤ N) :
    u i = (((1 - p) / p) ^ i - ((1 - p) / p) ^ N) / (1 - ((1 - p) / p) ^ N) := by
  let r := (1 - p) / p
  have rNotOne : r ≠ 1 := by
    intro one
    have equality := (div_eq_iff positive.ne').mp one
    exact biased (by linarith only [equality])
  have sumIdentity (n : ℕ) : (∑ k ∈ Finset.range n, r ^ k) * (1 - r) = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have formula := ruin_boundary_recurrence_solution positive atMostOne nonempty atZero atLimit law inside
  change u i = 1 - (∑ k ∈ Finset.range i, r ^ k) / (∑ k ∈ Finset.range N, r ^ k) at formula
  rw [formula, ← mul_div_mul_right _ _ (sub_ne_zero.mpr (Ne.symm rNotOne)), sumIdentity, sumIdentity]
  have rNonneg : 0 ≤ r := div_nonneg (sub_nonneg.mpr atMostOne) positive.le
  have denom : 1 - r ^ N ≠ 0 := by
    intro zero
    have lower := one_le_geometric_sum rNonneg nonempty
    have prodZero := (sumIdentity N).trans zero
    exact (mul_ne_zero (zero_lt_one.trans_le lower).ne' (sub_ne_zero.mpr rNotOne.symm)) prodZero
  change 1 - (1 - r ^ i) / (1 - r ^ N) = (r ^ i - r ^ N) / (1 - r ^ N)
  field_simp [denom]
  ring

noncomputable def ruinBy (N : ℕ) (p : ℝ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | n + 1, i =>
    if i = 0 then 1
    else if N ≤ i then 0
    else p * ruinBy N p n (i + 1) + (1 - p) * ruinBy N p n (i - 1)

theorem ruin_by_bounds (N : ℕ) {p : ℝ} (nonnegative : 0 ≤ p) (atMostOne : p ≤ 1) (n i : ℕ) :
    0 ≤ ruinBy N p n i ∧ ruinBy N p n i ≤ 1 := by
  induction n generalizing i with
  | zero =>
    by_cases atZero : i = 0 <;> simp [ruinBy, atZero]
  | succ n ih =>
    by_cases atZero : i = 0
    · simp [ruinBy, atZero]
    by_cases outside : N ≤ i
    · simp [ruinBy, atZero, outside]
    rw [ruinBy, ite_eq_right atZero, ite_eq_right outside]
    have failure := sub_nonneg.mpr atMostOne
    refine ⟨add_nonneg (mul_nonneg nonnegative (ih _).1) (mul_nonneg failure (ih _).1), ?_⟩
    calc
      _ ≤ p * 1 + (1 - p) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (ih _).2 nonnegative) (mul_le_mul_of_nonneg_left (ih _).2 failure)
      _ = _ := by ring

theorem ruin_by_monotone (N : ℕ) {p : ℝ} (nonnegative : 0 ≤ p) (atMostOne : p ≤ 1) (i : ℕ) :
    Monotone (fun n => ruinBy N p n i) := by
  suffices ∀ n i, ruinBy N p n i ≤ ruinBy N p (n + 1) i from monotone_nat_of_le_succ fun n => this n i
  intro n
  induction n with
  | zero =>
    intro i
    by_cases atZero : i = 0
    · simp [ruinBy, atZero]
    simpa only [ruinBy, ite_eq_right atZero] using (ruin_by_bounds N nonnegative atMostOne 1 i).1
  | succ n ih =>
    intro i
    by_cases atZero : i = 0
    · simp [ruinBy, atZero]
    by_cases outside : N ≤ i
    · simp [ruinBy, atZero, outside]
    have step (k : ℕ) : ruinBy N p (k + 1) i = p * ruinBy N p k (i + 1) + (1 - p) * ruinBy N p k (i - 1) := by
      rw [ruinBy, ite_eq_right atZero, ite_eq_right outside]
    rw [step (n + 1), step n]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) nonnegative)
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr atMostOne))

noncomputable def ruinProbability (N : ℕ) (p : ℝ) (i : ℕ) : ℝ := ⨆ n : ℕ, ruinBy N p n i

theorem ruin_by_tends_to_eventual_ruin (N i : ℕ) {p : ℝ} (nonnegative : 0 ≤ p) (atMostOne : p ≤ 1) :
    Tendsto (fun n => ruinBy N p n i) atTop (𝓝 (ruinProbability N p i)) :=
  tendsto_atTop_ciSup (ruin_by_monotone N nonnegative atMostOne i)
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (ruin_by_bounds N nonnegative atMostOne n i).2⟩

theorem eventual_ruin_satisfies_boundary_recurrence {N : ℕ} (nonempty : 0 < N)
    {p : ℝ} (nonnegative : 0 ≤ p) (atMostOne : p ≤ 1) :
    ruinProbability N p 0 = 1 ∧ ruinProbability N p N = 0 ∧
      ∀ i, 0 < i → i < N → ruinProbability N p i =
        p * ruinProbability N p (i + 1) + (1 - p) * ruinProbability N p (i - 1) := by
  have limit (i : ℕ) := ruin_by_tends_to_eventual_ruin N i nonnegative atMostOne
  have atZero (n : ℕ) : ruinBy N p n 0 = 1 := by cases n <;> simp [ruinBy]
  have atLimit (n : ℕ) : ruinBy N p n N = 0 := by cases n <;> simp [ruinBy, nonempty.ne']
  refine ⟨tendsto_nhds_unique (limit 0) ?_, tendsto_nhds_unique (limit N) ?_, fun i hi hN => ?_⟩
  · simp only [atZero, tendsto_const_nhds]
  · simp only [atLimit, tendsto_const_nhds]
  · have mixture := ((limit (i + 1)).const_mul p).add ((limit (i - 1)).const_mul (1 - p))
    apply tendsto_nhds_unique ((limit i).comp (tendsto_add_atTop_nat 1))
    apply mixture.congr
    intro n
    exact (by rw [ruinBy, ite_eq_right hi.ne', ite_eq_right (not_le_of_gt hN)] :
      ruinBy N p (n + 1) i = _).symm

theorem eventual_ruin_fair {N i : ℕ} (nonempty : 0 < N) (inside : i ≤ N) :
    ruinProbability N (1 / 2) i = 1 - (i : ℝ) / N := by
  obtain ⟨atZero, atLimit, law⟩ := eventual_ruin_satisfies_boundary_recurrence nonempty
    (p := 1 / 2) (by norm_num) (by norm_num)
  exact ruin_unbiased_solution nonempty atZero atLimit law inside

theorem eventual_ruin_biased {N i : ℕ} {p : ℝ} (nonempty : 0 < N) (inside : i ≤ N)
    (positive : 0 < p) (atMostOne : p ≤ 1) (biased : p ≠ 1 / 2) :
    ruinProbability N p i = (((1 - p) / p) ^ i - ((1 - p) / p) ^ N) / (1 - ((1 - p) / p) ^ N) := by
  obtain ⟨atZero, atLimit, law⟩ := eventual_ruin_satisfies_boundary_recurrence nonempty positive.le atMostOne
  exact ruin_biased_solution positive atMostOne biased nonempty atZero atLimit law inside

end MathTraverse.ProbabilityRecurrences
