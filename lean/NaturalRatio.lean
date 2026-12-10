module

public import NaturalDivision

@[expose] public section

namespace MathTraverse

theorem mul_one (a : Natural) : mul a one = a := by rw [mul_comm, one_mul]

private theorem one_le_of_ne_zero {a : Natural} (ha : a ≠ .zero) : one ≤ a :=
  succ_le_of_lt (show Natural.zero < a from ⟨zero_le a, Ne.symm ha⟩)

theorem le_of_dvd {a b : Natural} (hb : b ≠ .zero) (h : a ∣ b) : a ≤ b := by
  obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ .zero := by
    intro he
    subst k
    exact hb hk.symm
  have hle := mul_le_mul_right (one_le_of_ne_zero hk0) a
  rw [one_mul, mul_comm k a, hk] at hle
  exact hle

theorem eq_one_of_dvd_one {a : Natural} (h : a ∣ one) : a = one := by
  have h₁ : one ≠ .zero := succ_ne_zero .zero
  have ha : a ≠ .zero := by
    intro he
    obtain ⟨k, hk⟩ := h
    rw [he, zero_mul] at hk
    exact h₁ hk.symm
  exact le_antisymm (le_of_dvd h₁ h) (one_le_of_ne_zero ha)

def IsGcd (a b g : Natural) : Prop :=
  g ∣ a ∧ g ∣ b ∧ ∀ d, d ∣ a → d ∣ b → d ∣ g

theorem gcd_exists (a b : Natural) : ∃ g, IsGcd a b g := by
  apply strong_induction (fun b => ∀ a, ∃ g, IsGcd a b g) _ b a
  intro b ih a
  by_cases hb : b = .zero
  · subst b
    exact ⟨a, ⟨one, mul_one a⟩, ⟨.zero, rfl⟩, fun _ h _ => h⟩
  · obtain ⟨q, r, he, hr⟩ := quot_rem_exists a b hb
    obtain ⟨g, hga, hgb, hg⟩ := ih r hr b
    have h := (common_divisors_remainder he g).mpr ⟨hga, hgb⟩
    refine ⟨g, h.1, h.2, ?_⟩
    intro d hda hdb
    have h := (common_divisors_remainder he d).mp ⟨hda, hdb⟩
    exact hg d h.1 h.2

def Coprime (a b : Natural) : Prop := ∀ d, d ∣ a → d ∣ b → d = one

theorem coprime_divisor_of_product {a b c : Natural} (ha : a ≠ .zero) (hb : b ≠ .zero)
    (hc : Coprime a b) (hd : a ∣ mul b c) : a ∣ c := by
  obtain ⟨l, hl, least⟩ := least_common_multiple_exists ha hb
  obtain ⟨d, hd'⟩ := least_common_multiple_dvd hl least
    (show a ∣ mul a b from ⟨b, rfl⟩) (show b ∣ mul a b from ⟨a, mul_comm b a⟩)
  obtain ⟨k, hk⟩ := hl.2.1
  obtain ⟨m, hm⟩ := hl.2.2
  have hdk : mul d k = b := by
    rw [mul_comm d k]
    apply mul_right_cancel ha
    rw [mul_comm (mul k d) a, ← mul_assoc, hk, hd', mul_comm b a]
  have hdm : mul d m = a := by
    rw [mul_comm d m]
    apply mul_right_cancel hb
    rw [mul_comm (mul m d) b, ← mul_assoc, hm, hd']
  have hd1 : d = one := hc d ⟨m, hdm⟩ ⟨k, hdk⟩
  rw [hd1, mul_one] at hd'
  obtain ⟨j, hj⟩ := least_common_multiple_dvd hl least hd
    (show b ∣ mul b c from ⟨c, rfl⟩)
  refine ⟨j, mul_right_cancel hb ?_⟩
  rw [mul_comm (mul a j) b, ← mul_assoc, mul_comm b a, ← hd', hj, mul_comm b c]

structure Ratio where
  first : Natural
  second : Natural
  first_nonzero : first ≠ .zero
  second_nonzero : second ≠ .zero

def Ratio.Same (x y : Ratio) : Prop := mul x.first y.second = mul x.second y.first

theorem Ratio.same_refl (x : Ratio) : x.Same x := mul_comm _ _

theorem Ratio.same_symm {x y : Ratio} (h : x.Same y) : y.Same x := by
  change mul y.first x.second = mul y.second x.first
  rw [mul_comm y.first x.second, mul_comm y.second x.first, h]

private theorem mul_swap_right (a b c : Natural) :
    mul (mul a b) c = mul (mul a c) b := by
  rw [mul_assoc, mul_comm b c, ← mul_assoc]

theorem cross_mul_trans {a b c d e f : Natural} (hd : d ≠ .zero)
    (h₁ : mul a d = mul b c) (h₂ : mul c f = mul d e) : mul a f = mul b e := by
  apply mul_right_cancel hd
  rw [mul_swap_right a, h₁, mul_assoc, h₂, ← mul_assoc, mul_swap_right b]

theorem Ratio.same_trans {x y z : Ratio} (hxy : x.Same y) (hyz : y.Same z) : x.Same z :=
  cross_mul_trans y.second_nonzero hxy hyz

def Ratio.scale (x : Ratio) (k : Natural) (hk : k ≠ .zero) : Ratio :=
  ⟨mul x.first k, mul x.second k, mul_ne_zero x.first_nonzero hk, mul_ne_zero x.second_nonzero hk⟩

theorem Ratio.same_scale (x : Ratio) (k : Natural) (hk : k ≠ .zero) : x.Same (x.scale k hk) := by
  change mul x.first (mul x.second k) = mul x.second (mul x.first k)
  rw [← mul_assoc, mul_comm x.first x.second, mul_assoc]

theorem Ratio.reduced_exists (x : Ratio) : ∃ y, x.Same y ∧ Coprime y.first y.second := by
  obtain ⟨g, hga, hgb, hg⟩ := gcd_exists x.first x.second
  obtain ⟨a, ha⟩ := hga
  obtain ⟨b, hb⟩ := hgb
  have hg0 : g ≠ .zero := by
    intro he
    rw [he, zero_mul] at ha
    exact x.first_nonzero ha.symm
  have ha0 : a ≠ .zero := by
    intro he
    rw [he] at ha
    exact x.first_nonzero ha.symm
  have hb0 : b ≠ .zero := by
    intro he
    rw [he] at hb
    exact x.second_nonzero hb.symm
  let y : Ratio := ⟨a, b, ha0, hb0⟩
  refine ⟨y, ?_, ?_⟩
  · change mul x.first b = mul x.second a
    rw [← ha, ← hb, mul_swap_right]
  · intro d ⟨u, hu⟩ ⟨v, hv⟩
    have hda : mul g d ∣ x.first := ⟨u, by rw [mul_assoc, hu, ha]⟩
    have hdb : mul g d ∣ x.second := ⟨v, by rw [mul_assoc, hv, hb]⟩
    obtain ⟨k, hk⟩ := hg (mul g d) hda hdb
    have hk1 : mul d k = one := by
      apply mul_right_cancel hg0
      rw [mul_comm (mul d k) g, ← mul_assoc, hk, one_mul]
    exact eq_one_of_dvd_one ⟨k, hk1⟩

theorem Ratio.reduced_unique {x y : Ratio} (h : x.Same y)
    (hx : Coprime x.first x.second) (hy : Coprime y.first y.second) :
    x.first = y.first ∧ x.second = y.second := by
  have hxy : x.first ∣ y.first :=
    coprime_divisor_of_product x.first_nonzero x.second_nonzero hx ⟨y.second, h⟩
  have hyx : y.first ∣ x.first :=
    coprime_divisor_of_product y.first_nonzero y.second_nonzero hy ⟨x.second, Ratio.same_symm h⟩
  have he := le_antisymm (le_of_dvd y.first_nonzero hxy) (le_of_dvd x.first_nonzero hyx)
  refine ⟨he, Eq.symm (mul_right_cancel x.first_nonzero ?_)⟩
  rw [mul_comm y.second x.first, h, he, mul_comm x.second y.first, ← he]

end MathTraverse
