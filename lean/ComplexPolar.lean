module

public import Euler
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace MathTraverse.ComplexPolar

noncomputable def direction (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

noncomputable def polar (r θ : ℝ) : ℂ := (r : ℂ) * direction θ

theorem direction_mul (α β : ℝ) : direction α * direction β = direction (α + β) := by
  apply Complex.ext
  · simpa only [Complex.mul_re, direction] using (Real.cos_add α β).symm
  · simp only [Complex.mul_im, direction]
    rw [Real.sin_add, add_comm]

theorem polar_mul (r s α β : ℝ) : polar r α * polar s β = polar (r * s) (α + β) := by
  unfold polar
  rw [Complex.ofReal_mul, ← direction_mul]
  ring

theorem mul_polar_coordinates (z : ℂ) (r θ : ℝ) :
    (z * polar r θ).re = r * (Real.cos θ * z.re - Real.sin θ * z.im) ∧
    (z * polar r θ).im = r * (Real.sin θ * z.re + Real.cos θ * z.im) := by
  constructor <;>
    simp only [polar, direction, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero] <;> ring

theorem direction_zero : direction 0 = 1 := by
  apply Complex.ext
  · exact Real.cos_zero
  · exact Real.sin_zero

theorem direction_norm (θ : ℝ) : ‖direction θ‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  change Real.sqrt (Real.cos θ ^ 2 + Real.sin θ ^ 2) = 1
  rw [add_comm, Real.sin_sq_add_cos_sq, Real.sqrt_one]

theorem polar_norm {r : ℝ} (nonnegative : 0 ≤ r) (θ : ℝ) : ‖polar r θ‖ = r := by
  rw [polar, norm_mul, direction_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nonnegative]

theorem direction_coordinates (θ : ℝ) : direction θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  apply Complex.ext <;>
    simp only [direction, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add, mul_one]

theorem polar_arg (z : ℂ) : polar ‖z‖ z.arg = z := by
  rw [polar, direction_coordinates, Complex.ofReal_cos, Complex.ofReal_sin]
  exact Complex.norm_mul_cos_add_sin_mul_I z

theorem direction_inv (θ : ℝ) : (direction θ)⁻¹ = direction (-θ) := by
  have product : direction (-θ) * direction θ = 1 := by
    rw [direction_mul, neg_add_cancel, direction_zero]
  exact (eq_inv_of_mul_eq_one_left product).symm

theorem de_moivre_nat (θ : ℝ) (n : ℕ) : direction θ ^ n = direction ((n : ℝ) * θ) := by
  induction n with
  | zero => simp [direction_zero]
  | succ n ih => rw [pow_succ, ih, direction_mul, Nat.cast_succ, add_mul, one_mul]

theorem de_moivre (θ : ℝ) (n : ℤ) : direction θ ^ n = direction ((n : ℝ) * θ) := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using de_moivre_nat θ n
  | negSucc n =>
    rw [zpow_negSucc, de_moivre_nat, direction_inv, Int.cast_negSucc]
    congr 1
    push_cast
    ring

theorem polar_pow (r θ : ℝ) (n : ℕ) : polar r θ ^ n = polar (r ^ n) ((n : ℝ) * θ) := by
  rw [polar, mul_pow, de_moivre_nat, polar, Complex.ofReal_pow]

theorem direction_eq_exp (θ : ℝ) : direction θ = Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [MathTraverse.Euler.euler_formula, direction_coordinates]

theorem direction_eq_iff_integer_turns {α β : ℝ} :
    direction α = direction β ↔ ∃ k : ℤ, α = β + 2 * Real.pi * (k : ℝ) := by
  simp only [direction_eq_exp, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, eq⟩
    refine ⟨k, ?_⟩
    have im := congrArg Complex.im eq
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_one, mul_zero, zero_mul, add_zero, sub_zero] at im
    linear_combination im
  · rintro ⟨k, eq⟩
    refine ⟨k, ?_⟩
    rw [eq]
    push_cast
    ring

noncomputable def rootCandidate (n : ℕ) (s θ : ℝ) (k : Fin n) : ℂ :=
  polar (s ^ (1 / (n : ℝ))) ((θ + 2 * Real.pi * (k.val : ℝ)) / (n : ℝ))

private theorem radius_pow {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    (s ^ (1 / (n : ℝ))) ^ n = s := by
  rw [← Real.rpow_mul_natCast hs, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]

theorem rootCandidate_pow {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) (k : Fin n) :
    rootCandidate n s θ k ^ n = polar s θ := by
  rw [rootCandidate, polar_pow, radius_pow hn hs, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  have turn : direction (θ + 2 * Real.pi * (k.val : ℝ)) = direction θ :=
    direction_eq_iff_integer_turns.mpr ⟨(k.val : ℤ), by simp only [Int.cast_natCast]⟩
  unfold polar
  rw [turn]

theorem exists_rootCandidate_of_pow {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) {θ : ℝ} {z : ℂ}
    (equation : z ^ n = polar s θ) : ∃ j : Fin n, z = rootCandidate n s θ j := by
  have h := equation
  rw [← polar_arg z, polar_pow] at h
  have norms := congrArg norm h
  rw [polar_norm (pow_nonneg (norm_nonneg z) _) _, polar_norm hs.le] at norms
  have radiusPos := Real.rpow_pos_of_pos hs (1 / (n : ℝ))
  have radius : ‖z‖ = s ^ (1 / (n : ℝ)) :=
    (pow_left_inj₀ (norm_nonneg z) radiusPos.le hn.ne').mp (norms.trans (radius_pow hn hs.le).symm)
  unfold polar at h
  rw [norms] at h
  have directions := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') h
  obtain ⟨k, angleEq⟩ := direction_eq_iff_integer_turns.mp directions
  have nInt : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have modNonnegative : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ nInt.ne'
  have modSmall : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ nInt
  let j : Fin n := ⟨(k % (n : ℤ)).toNat, by omega⟩
  have jInt : (j.val : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg modNonnegative
  have residue : (j.val : ℤ) + (n : ℤ) * (k / (n : ℤ)) = k := by
    rw [jInt, mul_comm, Int.emod_add_ediv_mul]
  have realResidue : (j.val : ℝ) + (n : ℝ) * ((k / (n : ℤ) : ℤ) : ℝ) = (k : ℝ) := by
    exact_mod_cast residue
  have posN : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨j, ?_⟩
  calc
    z = polar ‖z‖ z.arg := (polar_arg z).symm
    _ = rootCandidate n s θ j := by
      rw [rootCandidate, radius]
      unfold polar
      congr 1
      apply direction_eq_iff_integer_turns.mpr
      refine ⟨k / (n : ℤ), ?_⟩
      apply (mul_left_cancel₀ posN.ne')
      rw [mul_add, mul_div_cancel₀ _ posN.ne', angleEq, ← realResidue]
      ring

theorem rootCandidate_injective {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    Function.Injective (rootCandidate n s θ) := by
  intro j k eq
  have radiusPos := Real.rpow_pos_of_pos hs (1 / (n : ℝ))
  unfold rootCandidate polar at eq
  have directions := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr radiusPos.ne') eq
  obtain ⟨l, angleEq⟩ := direction_eq_iff_integer_turns.mp directions
  have posN : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have scaled := congrArg (fun x : ℝ => (n : ℝ) * x) angleEq
  simp only [mul_add, mul_div_cancel₀ _ posN.ne'] at scaled
  have turns : (j.val : ℝ) - (k.val : ℝ) = (n : ℝ) * (l : ℝ) := by
    have product : (2 * Real.pi) * ((j.val : ℝ) - (k.val : ℝ) - (n : ℝ) * (l : ℝ)) = 0 := by
      linear_combination scaled
    exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (by positivity))
  have jUpper : (j.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.isLt
  have kUpper : (k.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.isLt
  have interval : -(n : ℝ) < (j.val : ℝ) - (k.val : ℝ) ∧ (j.val : ℝ) - (k.val : ℝ) < (n : ℝ) := by
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val, Nat.cast_nonneg (α := ℝ) k.val]
  rw [turns] at interval
  have lo : (-1 : ℝ) < l := by
    apply (mul_lt_mul_iff_of_pos_left posN).mp
    simpa only [mul_neg, mul_one] using interval.1
  have hi : (l : ℝ) < 1 := by
    apply (mul_lt_mul_iff_of_pos_left posN).mp
    simpa only [mul_one] using interval.2
  have zero : l = 0 := by
    have lower : (-1 : ℤ) < l := by exact_mod_cast lo
    have upper : l < 1 := by exact_mod_cast hi
    omega
  rw [zero, Int.cast_zero, mul_zero] at turns
  exact Fin.ext (Nat.cast_inj.mp (sub_eq_zero.mp turns))

theorem roots_eq_range {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    {z : ℂ | z ^ n = polar s θ} = Set.range (rootCandidate n s θ) := by
  ext z
  constructor
  · intro equation
    obtain ⟨j, eq⟩ := exists_rootCandidate_of_pow hn hs equation
    exact ⟨j, eq.symm⟩
  · rintro ⟨j, rfl⟩
    exact rootCandidate_pow hn hs.le θ j

noncomputable def rootsEquivFin {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    Fin n ≃ {z : ℂ // z ^ n = polar s θ} :=
  Equiv.ofBijective (fun j => ⟨rootCandidate n s θ j, rootCandidate_pow hn hs.le θ j⟩)
    ⟨fun _ _ eq => rootCandidate_injective hn hs θ (congrArg Subtype.val eq),
      fun z => by
        obtain ⟨j, eq⟩ := exists_rootCandidate_of_pow hn hs z.property
        exact ⟨j, Subtype.ext eq.symm⟩⟩

noncomputable def rootsOfNonzeroEquivFin {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : w ≠ 0) :
    Fin n ≃ {z : ℂ // z ^ n = w} := by
  simpa only [polar_arg] using rootsEquivFin hn (norm_pos_iff.mpr hw) w.arg

theorem unity_rootCandidate_eq_power {n : ℕ} (k : Fin n) :
    rootCandidate n 1 0 k = direction (2 * Real.pi / (n : ℝ)) ^ k.val := by
  rw [rootCandidate, de_moivre_nat, Real.one_rpow, polar, Complex.ofReal_one, one_mul, zero_add]
  congr 1
  ring

theorem pow_eq_zero_iff {n : ℕ} (hn : 0 < n) (z : ℂ) : z ^ n = 0 ↔ z = 0 := by
  constructor
  · intro power
    by_contra nonzero
    exact pow_ne_zero n nonzero power
  · rintro rfl
    exact zero_pow hn.ne'

end MathTraverse.ComplexPolar
