module

public import ProbabilityLimitLaws
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
namespace MathTraverse.StatisticalInference

open MeasureTheory ProbabilityTheory
open scoped BigOperators

private def chooseByDivision (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chooseByDivision n k * (n - k) / (k + 1)

private theorem chooseByDivision_eq (n k : ℕ) : chooseByDivision n k = n.choose k := by
  induction k with
  | zero => simp [chooseByDivision]
  | succ k ih =>
      rw [chooseByDivision, ih, ← Nat.choose_succ_right_eq,
        Nat.mul_div_cancel _ (Nat.succ_pos k)]

private def choosePrefix (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => choosePrefix n k + chooseByDivision n k

private theorem choosePrefix_eq_sum (n k : ℕ) :
    choosePrefix n k = ∑ i ∈ Finset.range k, n.choose i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [choosePrefix, ih, chooseByDivision_eq, Finset.sum_range_succ]

def fairCoinTwoSidedP : ℚ :=
  (↑(∑ k ∈ Finset.range 41, ((100 : ℕ).choose k + (100 : ℕ).choose (100 - k))) : ℚ) / 2 ^ 100

theorem fair_coin_two_sided_exact_value :
    fairCoinTwoSidedP = 72114023225732984196677525200 / 1267650600228229401496703205376 := by
  have equalCoefficients : ∀ k ∈ Finset.range 41, (100 : ℕ).choose (100 - k) = (100 : ℕ).choose k := by
    intro k inside
    exact Nat.choose_symm (by have := Finset.mem_range.mp inside; omega)
  have paired : (∑ k ∈ Finset.range 41, ((100 : ℕ).choose k + (100 : ℕ).choose (100 - k))) =
      2 * ∑ k ∈ Finset.range 41, (100 : ℕ).choose k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [equalCoefficients k hk, two_mul]
  have counted : 2 * choosePrefix 100 41 = 72114023225732984196677525200 := by decide
  rw [fairCoinTwoSidedP, paired, ← choosePrefix_eq_sum, counted]
  norm_num

theorem fair_coin_does_not_reject_at_five_percent :
    56 / 1000 < fairCoinTwoSidedP ∧ fairCoinTwoSidedP < 57 / 1000 := by
  rw [fair_coin_two_sided_exact_value]
  norm_num

theorem centered_sum_of_squares (X : ℕ → ℝ) {n : ℕ} (positive : 0 < n) (μ : ℝ) :
    let m := (∑ i ∈ Finset.range n, X i) / n
    (∑ i ∈ Finset.range n, (X i - m) ^ 2) =
      (∑ i ∈ Finset.range n, (X i - μ) ^ 2) - (n : ℝ) * (m - μ) ^ 2 := by
  intro m
  have centered : (∑ i ∈ Finset.range n, (X i - m)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    change (∑ i ∈ Finset.range n, X i) - (n : ℝ) * ((∑ i ∈ Finset.range n, X i) / n) = 0
    rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), sub_self]
  have split (i : ℕ) : (X i - μ) ^ 2 =
      (X i - m) ^ 2 + 2 * (m - μ) * (X i - m) + (m - μ) ^ 2 := by ring
  simp_rw [split]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, centered, mul_zero, add_zero,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_sub_cancel_right]

theorem sample_variance_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (squareIntegrable : MemLp (X 0) 2 P) (independent : iIndepFun X P)
    (sameLaw : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) {n : ℕ} (enough : 2 ≤ n) :
    let m := ProbabilityLimitLaws.sampleMean X n
    P[fun ω => (∑ i ∈ Finset.range n, (X i ω - m ω) ^ 2) / (n - 1 : ℝ)] = variance (X 0) P := by
  intro m
  let μ := P[X 0]
  have nPositive : 0 < n := by omega
  have square (i) : MemLp (X i) 2 P := (sameLaw i).memLp_iff.mpr squareIntegrable
  have mSquare : MemLp m 2 P := ProbabilityLimitLaws.sample_mean_memLp squareIntegrable sameLaw n
  obtain ⟨mean, dispersion⟩ := ProbabilityLimitLaws.sample_mean_moments squareIntegrable independent sameLaw
    nPositive.ne'
  change P[m] = μ at mean
  change variance m P = variance (X 0) P / n at dispersion
  have centered (i) : Integrable (fun ω => (X i ω - μ) ^ 2) P :=
    ((square i).sub (memLp_const μ)).integrable_sq
  have centeredMean : Integrable (fun ω => (m ω - μ) ^ 2) P :=
    (mSquare.sub (memLp_const μ)).integrable_sq
  have first (i) : P[fun ω => (X i ω - μ) ^ 2] = variance (X 0) P := by
    rw [← (sameLaw i).variance_eq, variance_eq_integral (square i).aemeasurable, (sameLaw i).integral_eq]
  have second : P[fun ω => (m ω - μ) ^ 2] = variance (X 0) P / n := by
    rw [← dispersion, variance_eq_integral mSquare.aemeasurable, mean]
  have split (ω) : (∑ i ∈ Finset.range n, (X i ω - m ω) ^ 2) =
      (∑ i ∈ Finset.range n, (X i ω - μ) ^ 2) - (n : ℝ) * (m ω - μ) ^ 2 :=
    centered_sum_of_squares (fun i => X i ω) nPositive μ
  have sumIntegrable : Integrable (fun ω => ∑ i ∈ Finset.range n, (X i ω - μ) ^ 2) P :=
    integrable_finsetSum _ fun i _ => centered i
  have castNonzero : (n : ℝ) ≠ 0 := by exact_mod_cast nPositive.ne'
  have denomNonzero : (n : ℝ) - 1 ≠ 0 := by
    have castEnough : (2 : ℝ) ≤ n := by exact_mod_cast enough
    linarith
  rw [integral_div]
  simp_rw [split]
  rw [integral_sub sumIntegrable (centeredMean.const_mul _), integral_finsetSum _ (fun i _ => centered i),
    integral_const_mul, second]
  simp_rw [first]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [castNonzero, denomNonzero]

end MathTraverse.StatisticalInference
