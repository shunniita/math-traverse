module

public import ArcComparison
public import Series
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section

namespace MathTraverse.Basel

open Finset Polynomial MathTraverse.Limits MathTraverse.Series

noncomputable def cotangentSquare (x : ℝ) : ℝ := (Real.cos x / Real.sin x) ^ 2

noncomputable def subdivisionAngle (m k : ℕ) : ℝ := ((k : ℝ) + 1) * Real.pi / (2 * (m : ℝ) + 1)

private theorem subdivisionAngle_mem_quarter {m k : ℕ} (member : k ∈ range m) :
    0 < subdivisionAngle m k ∧ subdivisionAngle m k < Real.pi / 2 := by
  have order : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp member)
  refine ⟨by unfold subdivisionAngle; positivity, ?_⟩
  unfold subdivisionAngle
  apply (div_lt_iff₀ (by positivity : 0 < 2 * (m : ℝ) + 1)).mpr
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr order)]

private theorem cotangentSquares_injective (m : ℕ) :
    Set.InjOn (fun k => cotangentSquare (subdivisionAngle m k)) (range m) := by
  suffices h : StrictAntiOn (fun k => cotangentSquare (subdivisionAngle m k)) (range m) from h.injOn
  intro i hi j hj ordered
  let x := subdivisionAngle m i
  let y := subdivisionAngle m j
  obtain ⟨x₀, x₁⟩ := subdivisionAngle_mem_quarter hi
  obtain ⟨y₀, y₁⟩ := subdivisionAngle_mem_quarter hj
  have less : x < y := by
    have cast : (i : ℝ) < j := Nat.cast_lt.mpr ordered
    dsimp only [x, y, subdivisionAngle]
    exact (div_lt_div_iff_of_pos_right (by positivity)).mpr
      (mul_lt_mul_of_pos_right (by linarith : (i : ℝ) + 1 < (j : ℝ) + 1) Real.pi_pos)
  have sx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi x₀ (by linarith [Real.pi_pos])
  have sy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi y₀ (by linarith [Real.pi_pos])
  have cy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], y₁⟩
  have s := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ x) y₁.le less.le
  have c := Real.cos_lt_cos_of_nonneg_of_le_pi x₀.le (by linarith [Real.pi_pos] : y ≤ Real.pi) less
  have cot : Real.cos y / Real.sin y < Real.cos x / Real.sin x := by
    apply (div_lt_div_iff₀ sy sx).mpr
    exact (mul_lt_mul_of_pos_right c sx).trans_le (mul_le_mul_of_nonneg_left s (cy.le.trans c.le))
  exact pow_lt_pow_left₀ cot (div_nonneg cy.le sy.le) (by decide)

private noncomputable def anglePolynomials : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 1)
  | n + 1 =>
    let (a, b) := anglePolynomials n
    (X * a - a - C 2 * b, X * b - b + C 2 * (X * a))

private theorem anglePolynomials_left_succ (m : ℕ) :
    (anglePolynomials (m + 1)).1 =
      X * (anglePolynomials m).1 - (anglePolynomials m).1 - C 2 * (anglePolynomials m).2 := rfl

private theorem anglePolynomials_right_succ (m : ℕ) :
    (anglePolynomials (m + 1)).2 =
      X * (anglePolynomials m).2 - (anglePolynomials m).2 + C 2 * (X * (anglePolynomials m).1) := rfl

private theorem anglePolynomials_top (m : ℕ) :
    (∀ n > m, (anglePolynomials m).1.coeff n = 0 ∧ (anglePolynomials m).2.coeff n = 0) ∧
      (anglePolynomials m).1.coeff m = 1 ∧ (anglePolynomials m).2.coeff m = 2 * (m : ℝ) + 1 := by
  induction m with
  | zero =>
    refine ⟨fun n positive => ?_, ?_⟩
    · simp [anglePolynomials, coeff_one, positive.ne']
    · simp [anglePolynomials]
  | succ m ih =>
    refine ⟨?_, ?_⟩
    · intro n hn
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨a, b⟩ := ih.1 n (by omega)
        obtain ⟨a', b'⟩ := ih.1 (n + 1) (by omega)
        rw [anglePolynomials_left_succ m, anglePolynomials_right_succ m]
        simp only [coeff_sub, coeff_add, coeff_X_mul, coeff_C_mul, a, b, a', b', mul_zero, sub_zero, add_zero,
          and_self]
    · obtain ⟨a, b⟩ := ih.1 (m + 1) (by omega)
      rw [anglePolynomials_left_succ m, anglePolynomials_right_succ m]
      simp only [coeff_sub, coeff_add, coeff_X_mul, coeff_C_mul, a, b, ih.2.1, ih.2.2, sub_zero, mul_zero,
        Nat.cast_succ]
      exact ⟨trivial, by ring⟩

private theorem anglePolynomials_second (m : ℕ) :
    (anglePolynomials (m + 1)).1.coeff m = -((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) + 1) ∧
      (anglePolynomials (m + 1)).2.coeff m =
        -(2 * ((m : ℝ) + 1) + 1) * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 1) - 1) / 3 := by
  induction m with
  | zero =>
    rw [anglePolynomials_left_succ 0, anglePolynomials_right_succ 0]
    norm_num [anglePolynomials, coeff_X_mul_zero]
  | succ m ih =>
    have top := (anglePolynomials_top (m + 1)).2
    rw [anglePolynomials_left_succ (m + 1), anglePolynomials_right_succ (m + 1)]
    simp only [coeff_sub, coeff_add, coeff_X_mul, coeff_C_mul, ih.1, ih.2, top.1, top.2, Nat.cast_succ]
    constructor <;> ring

private theorem anglePolynomials_value (m : ℕ) (v : ℝ) :
    (((v : ℂ) + Complex.I) ^ (2 * m + 1)).re = v * (anglePolynomials m).1.eval (v ^ 2) ∧
      (((v : ℂ) + Complex.I) ^ (2 * m + 1)).im = (anglePolynomials m).2.eval (v ^ 2) := by
  have re : (((v : ℂ) + Complex.I) ^ 2).re = v ^ 2 - 1 := by
    simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, add_zero, zero_add, mul_one]
  have im : (((v : ℂ) + Complex.I) ^ 2).im = 2 * v := by
    simp only [pow_two, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, add_zero, zero_add, mul_one, one_mul]
    ring
  induction m with
  | zero => simp [anglePolynomials]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add,
      anglePolynomials_left_succ m, anglePolynomials_right_succ m]
    simp only [Complex.mul_re, Complex.mul_im, ih.1, ih.2, re, im, eval_add, eval_sub, eval_mul, eval_X, eval_C]
    constructor <;> ring

private theorem cotangentSquare_root {m k : ℕ} (member : k ∈ range m) :
    (anglePolynomials m).2.IsRoot (cotangentSquare (subdivisionAngle m k)) := by
  let θ := subdivisionAngle m k
  let v := Real.cos θ / Real.sin θ
  let n := 2 * m + 1
  obtain ⟨θ₀, θ₁⟩ := subdivisionAngle_mem_quarter member
  have sine : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi θ₀ (by linarith [Real.pi_pos])
  have factor : (Real.sin θ : ℂ) * ((v : ℂ) + Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Euler.euler_formula]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact mul_div_cancel₀ _ sine.ne'
    · simp [Complex.mul_im, Complex.add_im]
  have scaled : (n : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp only [n, θ, subdivisionAngle]
    push_cast
    field_simp
  have phase : (n : ℂ) * ((θ : ℂ) * Complex.I) = ((((k + 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
    rw [← mul_assoc]
    exact congrArg (fun z : ℂ => z * Complex.I) (by exact_mod_cast scaled)
  have powers := congrArg (fun z : ℂ => z ^ n) factor
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_natCast_mul, phase, Euler.euler_formula] at powers
  have imaginary := congrArg Complex.im powers
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, mul_one, add_zero, Real.sin_nat_mul_pi] at imaginary
  change Real.sin θ ^ n * (((v : ℂ) + Complex.I) ^ (2 * m + 1)).im = 0 at imaginary
  rw [(anglePolynomials_value m v).2] at imaginary
  exact (mul_eq_zero.mp imaginary).resolve_left (pow_ne_zero _ sine.ne')

theorem finite_cotangent_square_sum (m : ℕ) :
    ∑ k ∈ range m, cotangentSquare (subdivisionAngle m k) = (m : ℝ) * (2 * (m : ℝ) - 1) / 3 := by
  classical
  cases m with
  | zero => simp
  | succ m =>
    let p := (anglePolynomials (m + 1)).2
    let values := (range (m + 1)).image (fun k => cotangentSquare (subdivisionAngle (m + 1) k))
    have top := anglePolynomials_top (m + 1)
    have lead : p.coeff (m + 1) = 2 * ((m + 1 : ℕ) : ℝ) + 1 := top.2.2
    have lead₀ : p.coeff (m + 1) ≠ 0 := by rw [lead]; positivity
    have degree : p.natDegree = m + 1 :=
      natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => (top.1 j hj).2)) lead₀
    have nonzero : p ≠ 0 := by intro h; exact lead₀ (by rw [h, coeff_zero])
    have card : values.card = m + 1 := by
      dsimp only [values]
      rw [card_image_of_injOn (cotangentSquares_injective (m + 1)), card_range]
    have subset : values.val ⊆ p.roots := by
      intro z hz
      obtain ⟨k, member, hk⟩ := mem_image.mp (show z ∈ values from hz)
      exact (mem_roots nonzero).mpr (hk ▸ cotangentSquare_root member)
    have multisets : values.val = p.roots := Multiset.eq_of_le_of_card_le
      ((Multiset.le_iff_subset values.nodup).mpr subset) (by
        change p.roots.card ≤ values.card
        rw [card, ← degree]
        exact card_roots' p)
    have split : p.Splits := splits_iff_card_roots.mpr (by
      rw [← multisets, degree]
      exact card)
    have total : p.roots.sum = ∑ k ∈ range (m + 1), cotangentSquare (subdivisionAngle (m + 1) k) := by
      rw [← multisets]
      calc
        _ = ∑ x ∈ values, x := by
          change values.val.sum = (values.val.map id).sum
          rw [Multiset.map_id]
        _ = _ := sum_image (cotangentSquares_injective (m + 1))
    have vieta := split.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
    rw [nextCoeff, leadingCoeff, degree, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
      lead, total] at vieta
    change (anglePolynomials (m + 1)).2.coeff m = _ at vieta
    rw [(anglePolynomials_second m).2] at vieta
    apply mul_right_cancel₀ (show 2 * ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 by positivity)
    push_cast at vieta ⊢
    nlinarith

theorem cotangent_square_bounds {x : ℝ} (positive : 0 < x) (quarter : x < Real.pi / 2) :
    cotangentSquare x ≤ 1 / x ^ 2 ∧ 1 / x ^ 2 ≤ cotangentSquare x + 1 := by
  obtain ⟨sin_le, le_tan⟩ := ArcComparison.sin_le_angle_le_tan positive quarter
  have sine := Real.sin_pos_of_pos_of_lt_pi positive (by linarith [Real.pi_pos])
  have cosine := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], quarter⟩
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ cosine] at le_tan
  have lower : Real.cos x / Real.sin x ≤ 1 / x :=
    (div_le_div_iff₀ sine positive).mpr (by simpa only [one_mul, mul_comm] using le_tan)
  have squared := pow_le_pow_left₀ (div_nonneg cosine.le sine.le) lower 2
  have upper := one_div_le_one_div_of_le (pow_pos sine _) (pow_le_pow_left₀ sine.le sin_le 2)
  have identity : 1 / Real.sin x ^ 2 = cotangentSquare x + 1 := by
    rw [cotangentSquare, div_pow]
    calc
      _ = (Real.cos x ^ 2 + Real.sin x ^ 2) / Real.sin x ^ 2 := by rw [add_comm, Real.sin_sq_add_cos_sq]
      _ = _ := by rw [add_div, div_self (pow_ne_zero 2 sine.ne')]
  rw [identity] at upper
  exact ⟨by simpa only [cotangentSquare, div_pow, one_pow] using squared, upper⟩

private noncomputable def reciprocalSquare (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2

private theorem partial_sum_bounds {m : ℕ}
    (finite : ∑ k ∈ range m, cotangentSquare (subdivisionAngle m k) =
      (m : ℝ) * (2 * (m : ℝ) - 1) / 3) :
    let d := 2 * (m : ℝ) + 1
    Real.pi ^ 2 / d ^ 2 * ((m : ℝ) * (2 * (m : ℝ) - 1) / 3) ≤ partialSums reciprocalSquare m ∧
      partialSums reciprocalSquare m ≤ Real.pi ^ 2 / d ^ 2 * ((m : ℝ) * (2 * (m : ℝ) + 2) / 3) := by
  dsimp only
  let d : ℝ := 2 * (m : ℝ) + 1
  have d₀ : 0 < d := by dsimp only [d]; positivity
  have lower := sum_le_sum (s := range m) (fun k hk =>
    (cotangent_square_bounds (subdivisionAngle_mem_quarter hk).1 (subdivisionAngle_mem_quarter hk).2).1)
  have upper := sum_le_sum (s := range m) (fun k hk =>
    (cotangent_square_bounds (subdivisionAngle_mem_quarter hk).1 (subdivisionAngle_mem_quarter hk).2).2)
  have term (k : ℕ) : 1 / subdivisionAngle m k ^ 2 = d ^ 2 / Real.pi ^ 2 * reciprocalSquare k := by
    unfold subdivisionAngle reciprocalSquare
    dsimp only [d]
    have k₀ : 0 < (k : ℝ) + 1 := by positivity
    field_simp [Real.pi_ne_zero, k₀.ne']
  have total : ∑ k ∈ range m, 1 / subdivisionAngle m k ^ 2 = d ^ 2 / Real.pi ^ 2 * partialSums reciprocalSquare m := by
    simp only [term, partialSums, mul_sum]
  rw [finite, total] at lower
  rw [total, sum_add_distrib, finite, sum_const, card_range, nsmul_eq_mul, mul_one] at upper
  have simplify : (m : ℝ) * (2 * (m : ℝ) - 1) / 3 + (m : ℝ) = (m : ℝ) * (2 * (m : ℝ) + 2) / 3 := by ring
  rw [simplify] at upper
  have inv : (Real.pi ^ 2 / d ^ 2) * (d ^ 2 / Real.pi ^ 2) = 1 := by
    field_simp [d₀.ne', Real.pi_ne_zero]
  have scale : 0 ≤ Real.pi ^ 2 / d ^ 2 := by positivity
  have left := mul_le_mul_of_nonneg_left lower scale
  have right := mul_le_mul_of_nonneg_left upper scale
  rw [← mul_assoc _ (d ^ 2 / Real.pi ^ 2), inv, one_mul] at left right
  exact ⟨left, right⟩

theorem basel_from_finite_cotangent_sums
    (finite : ∀ m : ℕ, ∑ k ∈ range m, cotangentSquare (subdivisionAngle m k) =
      (m : ℝ) * (2 * (m : ℝ) - 1) / 3) :
    SeriesConverges (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (ArcLength.geometricPi ^ 2 / 6) := by
  rw [ArcComparison.geometricPi_eq_realPi]
  intro ε ε₀
  obtain ⟨N, large⟩ := exists_nat_gt (Real.pi ^ 2 / ε)
  refine ⟨N, fun n hn => ?_⟩
  let m : ℝ := n
  let d := 2 * m + 1
  have m₀ : 0 ≤ m := Nat.cast_nonneg _
  have m₁ : 0 < m + 1 := by linarith
  have d₀ : 0 < d := by dsimp only [d]; linarith
  have L₀ : 0 ≤ Real.pi ^ 2 / 6 := by positivity
  obtain ⟨lo, hi⟩ := partial_sum_bounds (finite n)
  change Real.pi ^ 2 / d ^ 2 * (m * (2 * m - 1) / 3) ≤ partialSums reciprocalSquare n at lo
  change partialSums reciprocalSquare n ≤ Real.pi ^ 2 / d ^ 2 * (m * (2 * m + 2) / 3) at hi
  have upper : Real.pi ^ 2 / d ^ 2 * (m * (2 * m + 2) / 3) ≤ Real.pi ^ 2 / 6 := by
    have rewrite : Real.pi ^ 2 / d ^ 2 * (m * (2 * m + 2) / 3) =
        (Real.pi ^ 2 / 6) * ((4 * m * (m + 1)) / (d ^ 2)) := by ring
    rw [rewrite]
    exact mul_le_of_le_one_right L₀ ((div_le_one₀ (pow_pos d₀ _)).mpr (by dsimp only [d]; nlinarith))
  have errorEq : Real.pi ^ 2 / 6 - Real.pi ^ 2 / d ^ 2 * (m * (2 * m - 1) / 3) =
      (Real.pi ^ 2 / 6) * ((6 * m + 1) / d ^ 2) := by
    dsimp only [d]
    field_simp [show 2 * m + 1 ≠ 0 by linarith]
    ring
  have decay : (6 * m + 1) / d ^ 2 ≤ 6 / (m + 1) := by
    apply (div_le_div_iff₀ (pow_pos d₀ _) m₁).mpr
    dsimp only [d]
    nlinarith [sq_nonneg m]
  have small : Real.pi ^ 2 / (m + 1) < ε := by
    have le : (N : ℝ) ≤ m := Nat.cast_le.mpr hn
    have h : Real.pi ^ 2 / ε < m + 1 := by linarith
    exact (div_lt_iff₀ m₁).mpr (by simpa only [mul_comm] using (div_lt_iff₀ ε₀).mp h)
  change |partialSums reciprocalSquare n - Real.pi ^ 2 / 6| < ε
  rw [abs_of_nonpos (sub_nonpos.mpr (hi.trans upper)), neg_sub]
  calc
    _ ≤ Real.pi ^ 2 / 6 - Real.pi ^ 2 / d ^ 2 * (m * (2 * m - 1) / 3) := sub_le_sub_left lo _
    _ = _ := errorEq
    _ ≤ (Real.pi ^ 2 / 6) * (6 / (m + 1)) := mul_le_mul_of_nonneg_left decay L₀
    _ = Real.pi ^ 2 / (m + 1) := by ring
    _ < _ := small

theorem basel_series :
    SeriesConverges (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (ArcLength.geometricPi ^ 2 / 6) :=
  basel_from_finite_cotangent_sums finite_cotangent_square_sum

end MathTraverse.Basel
