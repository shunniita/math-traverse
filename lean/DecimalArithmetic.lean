module

public import DecimalCompleteness
public import Mathlib.Algebra.Field.TransferInstance
public import Mathlib.Algebra.Order.Ring.InjSurj
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section
namespace MathTraverse.DecimalArithmetic

open Filter Set DecimalReals
open scoped Topology

abbrev rationalDigits (q : ℚ) : Decimal := ofFraction q.num.toNat q.den q.den_pos

private theorem rationalDigits_value (q : ℚ) (nonnegative : 0 ≤ q) : (rationalDigits q).value = (q : ℝ) := by
  have numerator : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr nonnegative)
  rw [ofFraction_value, numerator]
  exact_mod_cast q.num_div_den

theorem rationalDigits_nonzero {q : ℚ} (positive : 0 < q) : (rationalDigits q).Nonzero := by
  apply (rationalDigits q).nonzero_iff_value_positive.mpr
  rw [rationalDigits_value _ positive.le]
  exact_mod_cast positive

def ofRational (q : ℚ) : SignedDecimal :=
  if negative : q < 0 then
    .negative (rationalDigits (-q)) (ofFraction_canonical _ _ _) (rationalDigits_nonzero (neg_pos.mpr negative))
  else .nonnegative (rationalDigits q) (ofFraction_canonical _ _ _)

@[simp] theorem ofRational_value (q : ℚ) : (ofRational q).value = (q : ℝ) := by
  unfold ofRational
  split_ifs with negative
  · change -(rationalDigits (-q)).value = (q : ℝ)
    rw [rationalDigits_value _ (neg_nonneg.mpr negative.le), Rat.cast_neg, neg_neg]
  · exact rationalDigits_value q (le_of_not_gt negative)

def truncationRat (d : Decimal) (n : ℕ) : ℚ := (d.prefix n : ℚ) / 10 ^ n

def upperRat (d : Decimal) (n : ℕ) : ℚ := truncationRat d n + 1 / 10 ^ n

@[simp] private theorem cast_truncationRat (d : Decimal) (n : ℕ) : (truncationRat d n : ℝ) = d.truncation n := by
  simp [truncationRat, Decimal.truncation]

@[simp] private theorem cast_upperRat (d : Decimal) (n : ℕ) : (upperRat d n : ℝ) = d.upperEndpoint n := by
  simp [upperRat, Decimal.upperEndpoint]

private theorem truncation_tendsto (d : Decimal) : Tendsto d.truncation atTop (𝓝 d.value) :=
  Limits.sequenceConverges_iff_tendsto.mp d.truncation_converges

private theorem upper_tendsto (d : Decimal) : Tendsto d.upperEndpoint atTop (𝓝 d.value) := by
  have pace := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 10⁻¹) (by norm_num : (10 : ℝ)⁻¹ < 1)
  change Tendsto (fun n => d.truncation n + 1 / (10 : ℝ) ^ n) atTop (𝓝 d.value)
  simpa only [inv_pow, one_div, add_zero] using (truncation_tendsto d).add pace

def lowerRat (a : SignedDecimal) : ℕ → ℚ :=
  match a with
  | .nonnegative d _ => truncationRat d
  | .negative d _ _ => fun n => -upperRat d n

private theorem lower_le_value (a : SignedDecimal) (n : ℕ) : (lowerRat a n : ℝ) ≤ a.value := by
  cases a with
  | nonnegative d _ => simpa only [lowerRat, cast_truncationRat, SignedDecimal.value] using d.truncation_le_value n
  | negative d _ _ =>
      simpa only [lowerRat, Rat.cast_neg, cast_upperRat, SignedDecimal.value] using neg_le_neg (d.value_le_upperEndpoint n)

private theorem lower_monotone (a : SignedDecimal) : Monotone (fun n => (lowerRat a n : ℝ)) := by
  cases a with
  | nonnegative d _ => simpa only [lowerRat, cast_truncationRat] using d.truncation_monotone
  | negative d _ _ =>
      intro m n ordered
      simpa only [lowerRat, Rat.cast_neg, cast_upperRat] using neg_le_neg (d.upperEndpoint_antitone ordered)

private theorem lower_tendsto (a : SignedDecimal) : Tendsto (fun n => (lowerRat a n : ℝ)) atTop (𝓝 a.value) := by
  cases a with
  | nonnegative d _ => simpa only [lowerRat, cast_truncationRat, SignedDecimal.value] using truncation_tendsto d
  | negative d _ _ =>
      simpa only [lowerRat, Rat.cast_neg, cast_upperRat, SignedDecimal.value] using (upper_tendsto d).neg

theorem hasRationalSup (f : ℕ → ℚ) (bounded : BddAbove (range fun n => (f n : ℝ))) :
    ∃ a : SignedDecimal, (∀ n, (ofRational (f n)).Leq a) ∧
      ∀ b, (∀ n, (ofRational (f n)).Leq b) → a.Leq b := by
  let digits := fun n => ofRational (f n)
  obtain ⟨bound, upper⟩ := bounded
  let upperDigits := signedRealEquiv.symm bound
  have inOrder : ∀ z ∈ range digits, SignedDecimal.Leq z upperDigits := by
    rintro _ ⟨n, rfl⟩
    rw [SignedDecimal.leq_iff_value_le, show upperDigits.value = bound from signedRealEquiv.apply_symm_apply bound,
      show (digits n).value = (f n : ℝ) from ofRational_value _]
    exact upper (mem_range_self n)
  obtain ⟨a, bounds, least⟩ := SignedDecimal.exists_least_upper_bound (range_nonempty digits) inOrder
  exact ⟨a, fun n => bounds _ (mem_range_self n), fun b h => least b (by rintro _ ⟨n, rfl⟩; exact h n)⟩

noncomputable def ofRationalSup (f : ℕ → ℚ) (bounded : BddAbove (range fun n => (f n : ℝ))) : SignedDecimal :=
  (hasRationalSup f bounded).choose

theorem ofRationalSup_value (f : ℕ → ℚ) (bounded : BddAbove (range fun n => (f n : ℝ))) :
    IsLUB (range fun n => (f n : ℝ)) (ofRationalSup f bounded).value := by
  unfold ofRationalSup
  obtain ⟨bounds, least⟩ := (hasRationalSup f bounded).choose_spec
  constructor
  · rintro _ ⟨n, rfl⟩
    simpa only [ofRational_value] using (SignedDecimal.leq_iff_value_le _ _).mp (bounds n)
  · intro b upper
    let digits := signedRealEquiv.symm b
    have digitsValue : digits.value = b := signedRealEquiv.apply_symm_apply b
    rw [← digitsValue, ← SignedDecimal.leq_iff_value_le]
    apply least
    intro n
    rw [SignedDecimal.leq_iff_value_le, ofRational_value, digitsValue]
    exact upper (mem_range_self n)

noncomputable def add (a b : SignedDecimal) : SignedDecimal :=
  ofRationalSup (fun n => lowerRat a n + lowerRat b n)
    ⟨a.value + b.value, by
      rintro _ ⟨n, rfl⟩
      simpa only [Rat.cast_add] using add_le_add (lower_le_value a n) (lower_le_value b n)⟩

theorem add_value (a b : SignedDecimal) : (add a b).value = a.value + b.value := by
  unfold add
  apply (ofRationalSup_value _ _).unique
  apply isLUB_of_tendsto_atTop
  · simpa only [Rat.cast_add] using (lower_monotone a).add (lower_monotone b)
  · simpa only [Rat.cast_add] using (lower_tendsto a).add (lower_tendsto b)

noncomputable def negate (a : SignedDecimal) : SignedDecimal := by
  classical
  exact match a with
  | .negative d canonical _ => .nonnegative d canonical
  | .nonnegative d canonical => if h : d.Nonzero then .negative d canonical h else a

theorem negate_value (a : SignedDecimal) : (negate a).value = -a.value := by
  cases a with
  | negative d canonical nonzero => simp [negate, SignedDecimal.value]
  | nonnegative d canonical =>
      unfold negate
      dsimp only
      split_ifs with nonzero
      · rfl
      · have zero : d.value = 0 := le_antisymm (le_of_not_gt (nonzero ∘ d.nonzero_iff_value_positive.mpr)) d.value_nonnegative
        simp [SignedDecimal.value, zero]

noncomputable def sub (a b : SignedDecimal) : SignedDecimal := add a (negate b)

theorem sub_value (a b : SignedDecimal) : (sub a b).value = a.value - b.value := by
  rw [sub, add_value, negate_value, sub_eq_add_neg]

def magnitude : SignedDecimal → Decimal
  | .nonnegative d _ => d
  | .negative d _ _ => d

def negativeSign : SignedDecimal → Bool
  | .nonnegative _ _ => false
  | .negative _ _ _ => true

private theorem value_from_magnitude (a : SignedDecimal) :
    a.value = if negativeSign a then -(magnitude a).value else (magnitude a).value := by
  cases a <;> rfl

private theorem truncation_nonnegative (d : Decimal) (n : ℕ) : 0 ≤ d.truncation n := by
  unfold Decimal.truncation
  positivity

noncomputable def multiplyMagnitudes (d e : Decimal) : SignedDecimal :=
  ofRationalSup (fun n => truncationRat d n * truncationRat e n)
    ⟨d.value * e.value, by
      rintro _ ⟨n, rfl⟩
      simp only [Rat.cast_mul, cast_truncationRat]
      exact mul_le_mul (d.truncation_le_value n) (e.truncation_le_value n)
        (truncation_nonnegative e n) d.value_nonnegative⟩

private theorem multiplyMagnitudes_value (d e : Decimal) : (multiplyMagnitudes d e).value = d.value * e.value := by
  unfold multiplyMagnitudes
  apply (ofRationalSup_value _ _).unique
  apply isLUB_of_tendsto_atTop
  · intro m n ordered
    simp only [Rat.cast_mul, cast_truncationRat]
    exact mul_le_mul (d.truncation_monotone ordered) (e.truncation_monotone ordered)
      (truncation_nonnegative e m) (truncation_nonnegative d n)
  · simpa only [Rat.cast_mul, cast_truncationRat] using (truncation_tendsto d).mul (truncation_tendsto e)

noncomputable def mul (a b : SignedDecimal) : SignedDecimal :=
  let product := multiplyMagnitudes (magnitude a) (magnitude b)
  if Bool.xor (negativeSign a) (negativeSign b) then negate product else product

theorem mul_value (a b : SignedDecimal) : (mul a b).value = a.value * b.value := by
  unfold mul
  rw [value_from_magnitude a, value_from_magnitude b]
  cases negativeSign a <;> cases negativeSign b <;> simp [negate_value, multiplyMagnitudes_value]

noncomputable def reciprocalMagnitude (d : Decimal) (positive : 0 < d.value) : SignedDecimal :=
  ofRationalSup (fun n => (upperRat d n)⁻¹)
    ⟨d.value⁻¹, by
      rintro _ ⟨n, rfl⟩
      simp only [Rat.cast_inv, cast_upperRat]
      exact inv_anti₀ positive (d.value_le_upperEndpoint n)⟩

private theorem reciprocalMagnitude_value (d : Decimal) (positive : 0 < d.value) :
    (reciprocalMagnitude d positive).value = d.value⁻¹ := by
  unfold reciprocalMagnitude
  apply (ofRationalSup_value _ _).unique
  apply isLUB_of_tendsto_atTop
  · intro m n ordered
    simp only [Rat.cast_inv, cast_upperRat]
    exact inv_anti₀ (positive.trans_le (d.value_le_upperEndpoint n)) (d.upperEndpoint_antitone ordered)
  · simpa only [Rat.cast_inv, cast_upperRat] using (upper_tendsto d).inv₀ positive.ne'

noncomputable def reciprocal (a : SignedDecimal) : SignedDecimal := by
  classical
  exact if nonzero : (magnitude a).Nonzero then
    let inverse := reciprocalMagnitude (magnitude a) ((magnitude a).nonzero_iff_value_positive.mp nonzero)
    if negativeSign a then negate inverse else inverse
  else a

theorem reciprocal_value (a : SignedDecimal) : (reciprocal a).value = a.value⁻¹ := by
  unfold reciprocal
  split_ifs with nonzero negative
  · rw [negate_value, reciprocalMagnitude_value, value_from_magnitude a, ite_eq_left negative, inv_neg]
  · rw [reciprocalMagnitude_value, value_from_magnitude a, ite_eq_right negative]
  · have zero : (magnitude a).value = 0 :=
      le_antisymm (le_of_not_gt (nonzero ∘ (magnitude a).nonzero_iff_value_positive.mpr)) (magnitude a).value_nonnegative
    rw [value_from_magnitude a, zero]
    simp

noncomputable def div (a b : SignedDecimal) : SignedDecimal := mul a (reciprocal b)

theorem div_value (a b : SignedDecimal) : (div a b).value = a.value / b.value := by
  rw [div, mul_value, reciprocal_value, div_eq_mul_inv]

@[instance_reducible] noncomputable def decimalField : Field SignedDecimal := signedRealEquiv.field

@[instance_reducible] noncomputable def decimalOrder : LinearOrder SignedDecimal := by
  classical
  exact signedRealEquiv.linearOrder

attribute [local instance] decimalField decimalOrder

theorem add_agrees_with_field (a b : SignedDecimal) : add a b = a + b := by
  apply signedRealEquiv.injective
  change (add a b).value = signedRealEquiv (signedRealEquiv.symm (a.value + b.value))
  rw [signedRealEquiv.apply_symm_apply, add_value]

theorem sub_agrees_with_field (a b : SignedDecimal) : sub a b = a - b := by
  apply signedRealEquiv.injective
  change (sub a b).value = signedRealEquiv (signedRealEquiv.symm (a.value - b.value))
  rw [signedRealEquiv.apply_symm_apply, sub_value]

theorem mul_agrees_with_field (a b : SignedDecimal) : mul a b = a * b := by
  apply signedRealEquiv.injective
  change (mul a b).value = signedRealEquiv (signedRealEquiv.symm (a.value * b.value))
  rw [signedRealEquiv.apply_symm_apply, mul_value]

theorem div_agrees_with_field (a b : SignedDecimal) : div a b = a / b := by
  apply signedRealEquiv.injective
  change (div a b).value = signedRealEquiv (signedRealEquiv.symm (a.value / b.value))
  rw [signedRealEquiv.apply_symm_apply, div_value]

theorem rational_embedding_agrees_with_field (q : ℚ) : ofRational q = (q : SignedDecimal) := by
  apply signedRealEquiv.injective
  change (ofRational q).value = signedRealEquiv (signedRealEquiv.symm (q : ℝ))
  rw [signedRealEquiv.apply_symm_apply, ofRational_value]

theorem decimal_order_agrees_with_prefix_order (a b : SignedDecimal) : a ≤ b ↔ a.Leq b :=
  (SignedDecimal.leq_iff_value_le a b).symm

theorem decimal_field_order_compatibility : IsStrictOrderedRing SignedDecimal :=
  Function.Injective.isStrictOrderedRing SignedDecimal.value
    (signedRealEquiv.apply_symm_apply 0) (signedRealEquiv.apply_symm_apply 1)
    (fun _ _ => signedRealEquiv.apply_symm_apply _) (fun _ _ => signedRealEquiv.apply_symm_apply _)
    Iff.rfl Iff.rfl

theorem decimal_order_complete {A : Set SignedDecimal} (nonempty : A.Nonempty) (bounded : BddAbove A) :
    ∃ s, IsLUB A s := by
  obtain ⟨b, upper⟩ := bounded
  obtain ⟨s, supUpper, least⟩ := SignedDecimal.exists_least_upper_bound nonempty
    (fun a ha => (decimal_order_agrees_with_prefix_order a b).mp (upper ha))
  exact ⟨s, fun a ha => (decimal_order_agrees_with_prefix_order a s).mpr (supUpper a ha),
    fun t upper => (decimal_order_agrees_with_prefix_order s t).mpr
      (least t fun a ha => (decimal_order_agrees_with_prefix_order a t).mp (upper ha))⟩

theorem decimal_add_preserves_strict_order {a b : SignedDecimal} (ordered : a < b) (c : SignedDecimal) :
    a + c < b + c := by
  change a.value < b.value at ordered
  rw [← add_agrees_with_field, ← add_agrees_with_field]
  change (add a c).value < (add b c).value
  simpa only [add_value] using add_lt_add_left ordered c.value

theorem decimal_product_positive {a b : SignedDecimal} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have zero : (0 : SignedDecimal).value = 0 := signedRealEquiv.apply_symm_apply 0
  change (0 : SignedDecimal).value < a.value at ha
  change (0 : SignedDecimal).value < b.value at hb
  rw [← mul_agrees_with_field]
  change (0 : SignedDecimal).value < (mul a b).value
  simp only [zero, mul_value] at ha hb ⊢
  exact mul_pos ha hb

end MathTraverse.DecimalArithmetic
