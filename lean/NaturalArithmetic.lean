module

public import NaturalNumbers

@[expose] public section

namespace MathTraverse

theorem add_left_cancel (a b c : Natural) (h : add c a = add c b) : a = b := by
  apply add_right_cancel a b c
  rw [add_comm a c, add_comm b c, h]

theorem add_eq_zero {a b : Natural} (h : add a b = .zero) :
    a = .zero ∧ b = .zero := by
  cases b with
  | zero => exact ⟨h, rfl⟩
  | succ b => exact False.elim (succ_ne_zero (add a b) h)

instance : LE Natural where
  le a b := ∃ d, add a d = b

instance : LT Natural where
  lt a b := a ≤ b ∧ a ≠ b

theorem le_refl (a : Natural) : a ≤ a := ⟨.zero, rfl⟩

theorem le_trans {a b c : Natural} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  obtain ⟨d, hd⟩ := hab
  obtain ⟨e, he⟩ := hbc
  exact ⟨add d e, by rw [← add_assoc, hd, he]⟩

theorem le_antisymm {a b : Natural} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  obtain ⟨d, hd⟩ := hab
  obtain ⟨e, he⟩ := hba
  have h : add a (add d e) = add a .zero := by
    rw [← add_assoc, hd, he]
    rfl
  have ⟨hd0, _⟩ := add_eq_zero (add_left_cancel _ _ _ h)
  rw [hd0] at hd
  exact hd

theorem zero_le (a : Natural) : Natural.zero ≤ a := ⟨a, zero_add a⟩

theorem succ_ne_self (a : Natural) : Natural.succ a ≠ a := by
  induction a with
  | zero => exact succ_ne_zero .zero
  | succ a ih => exact fun h => ih (succ_injective h)

theorem lt_succ (a : Natural) : a < .succ a :=
  ⟨⟨one, add_one a⟩, fun h => succ_ne_self a h.symm⟩

theorem le_total (a b : Natural) : a ≤ b ∨ b ≤ a := by
  induction a with
  | zero => exact Or.inl (zero_le b)
  | succ a ih =>
    rcases ih with ⟨d, hd⟩ | h
    · cases d with
      | zero =>
        change a = b at hd
        exact Or.inr (hd ▸ (lt_succ a).1)
      | succ d => exact Or.inl ⟨d, (succ_add a d).trans hd⟩
    · exact Or.inr (le_trans h (lt_succ a).1)

theorem lt_trichotomy (a b : Natural) :
    (a < b ∧ ¬ b ≤ a) ∨ a = b ∨ (b < a ∧ ¬ a ≤ b) := by
  classical
  by_cases heq : a = b
  · exact Or.inr (Or.inl heq)
  · rcases le_total a b with h | h
    · exact Or.inl ⟨⟨h, heq⟩, fun h' => heq (le_antisymm h h')⟩
    · exact Or.inr (Or.inr ⟨⟨h, Ne.symm heq⟩, fun h' => heq (le_antisymm h' h)⟩)

theorem succ_le_of_lt {a b : Natural} (h : a < b) : Natural.succ a ≤ b := by
  obtain ⟨⟨d, hd⟩, hne⟩ := h
  cases d with
  | zero => exact False.elim (hne hd)
  | succ d => exact ⟨d, (succ_add a d).trans hd⟩

private theorem add_swap_right (a b c : Natural) :
    add (add a b) c = add (add a c) b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

theorem add_le_add_right_iff (a b c : Natural) : add a c ≤ add b c ↔ a ≤ b := by
  constructor
  · intro ⟨d, hd⟩
    rw [add_swap_right] at hd
    exact ⟨d, add_right_cancel _ _ c hd⟩
  · intro ⟨d, hd⟩
    exact ⟨d, by rw [add_swap_right, hd]⟩

theorem lt_of_lt_of_le {a b c : Natural} (hab : a < b) (hbc : b ≤ c) : a < c := by
  refine ⟨le_trans hab.1 hbc, ?_⟩
  intro he
  subst c
  exact hab.2 (le_antisymm hab.1 hbc)

def IsDifference (a b x : Natural) : Prop := add b x = a

theorem difference_unique {a b x y : Natural}
    (hx : IsDifference a b x) (hy : IsDifference a b y) : x = y :=
  add_left_cancel x y b (hx.trans hy.symm)

theorem difference_exists_iff (a b : Natural) : (∃ x, IsDifference a b x) ↔ b ≤ a := Iff.rfl

theorem difference_add_right {a b x : Natural} (h : IsDifference a b x) (c : Natural) :
    IsDifference (add a c) (add b c) x := by
  change add (add b c) x = add a c
  rw [add_swap_right, h]

theorem difference_twice {a b c x : Natural} (h : IsDifference a (add b c) x) :
    ∃ y, IsDifference a b y ∧ IsDifference y c x :=
  ⟨add c x, (add_assoc b c x).symm.trans h, rfl⟩

theorem difference_of_difference {a b c x y : Natural}
    (hx : IsDifference a b x) (hy : IsDifference b c y) :
    IsDifference a y (add x c) := by
  change add y (add x c) = a
  rw [← add_assoc, add_swap_right, add_comm y c, hy, hx]

theorem no_difference_of_lt {a b : Natural} (h : a < b) :
    ¬ ∃ x, IsDifference a b x :=
  fun hba => h.2 (le_antisymm h.1 hba)

def mul (a : Natural) : Natural → Natural
  | .zero => .zero
  | .succ b => add (mul a b) a

theorem mul_add (a b c : Natural) : mul a (add b c) = add (mul a b) (mul a c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change add (mul a (add b c)) a = add (mul a b) (add (mul a c) a)
    rw [ih, add_assoc]

theorem mul_assoc (a b c : Natural) : mul (mul a b) c = mul a (mul b c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change add (mul (mul a b) c) (mul a b) = mul a (add (mul b c) b)
    rw [ih, mul_add]

theorem zero_mul (a : Natural) : mul .zero a = .zero := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

theorem one_mul (a : Natural) : mul one a = a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change add (mul one a) one = .succ a
    rw [ih, add_one]

theorem succ_mul (a b : Natural) : mul (.succ a) b = add (mul a b) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change add (mul (.succ a) b) (.succ a) = add (add (mul a b) a) (.succ b)
    rw [ih]
    exact congrArg Natural.succ (add_swap_right (mul a b) b a)

theorem mul_comm (a b : Natural) : mul a b = mul b a := by
  induction b with
  | zero => exact (zero_mul a).symm
  | succ b ih =>
    change add (mul a b) a = mul (.succ b) a
    rw [ih, succ_mul]

theorem add_mul (a b c : Natural) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm (add a b) c, mul_add, mul_comm c a, mul_comm c b]

theorem mul_ne_zero {a b : Natural} (ha : a ≠ .zero) (hb : b ≠ .zero) :
    mul a b ≠ .zero := by
  cases b with
  | zero => exact False.elim (hb rfl)
  | succ b => exact fun h => ha (add_eq_zero h).2

theorem mul_le_mul_right {a b : Natural} (h : a ≤ b) (c : Natural) : mul a c ≤ mul b c := by
  obtain ⟨d, hd⟩ := h
  exact ⟨mul d c, by rw [← add_mul, hd]⟩

theorem mul_lt_mul_right {a b c : Natural} (h : a < b) (hc : c ≠ .zero) : mul a c < mul b c := by
  refine ⟨mul_le_mul_right h.1 c, ?_⟩
  obtain ⟨d, hd⟩ := h.1
  have hd0 : d ≠ .zero := by
    intro he
    rw [he] at hd
    exact h.2 hd
  intro he
  have hz : add (mul a c) (mul d c) = add (mul a c) .zero := by
    rw [← add_mul, hd, ← he]
    rfl
  exact mul_ne_zero hd0 hc (add_left_cancel _ _ _ hz)

theorem mul_right_cancel {a b c : Natural} (hc : c ≠ .zero) (h : mul a c = mul b c) :
    a = b := by
  rcases lt_trichotomy a b with ⟨hab, _⟩ | he | ⟨hba, _⟩
  · exact False.elim ((mul_lt_mul_right hab hc).2 h)
  · exact he
  · exact False.elim ((mul_lt_mul_right hba hc).2 h.symm)

theorem mul_le_mul_right_iff (a b c : Natural) (hc : c ≠ .zero) :
    mul a c ≤ mul b c ↔ a ≤ b := by
  constructor
  · intro h
    rcases lt_trichotomy a b with ⟨hlt, _⟩ | he | ⟨hlt, _⟩
    · exact hlt.1
    · exact he ▸ le_refl a
    · have hs := mul_lt_mul_right hlt hc
      exact False.elim (hs.2 (le_antisymm hs.1 h))
  · intro h
    exact mul_le_mul_right h c

theorem le_zero {a : Natural} (h : a ≤ .zero) : a = .zero :=
  le_antisymm h (zero_le a)

theorem exists_least (P : Natural → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  apply Classical.byContradiction
  intro hn
  have noneBelow (n : Natural) : ∀ m, m ≤ n → ¬ P m := by
    induction n with
    | zero =>
      intro m hm hp
      cases le_zero hm
      exact hn ⟨.zero, hp, fun m _ => zero_le m⟩
    | succ n ih =>
      have notNext : ¬ P (.succ n) := by
        intro hp
        apply hn
        refine ⟨.succ n, hp, ?_⟩
        intro m hm
        rcases lt_trichotomy n m with ⟨hlt, _⟩ | he | ⟨hlt, _⟩
        · exact succ_le_of_lt hlt
        · exact False.elim (ih m (he ▸ le_refl n) hm)
        · exact False.elim (ih m hlt.1 hm)
      intro m hm hp
      rcases lt_trichotomy m (.succ n) with ⟨hlt, _⟩ | he | ⟨_, hnot⟩
      · obtain ⟨d, hd⟩ := succ_le_of_lt hlt
        have hmd : add m d = n := succ_injective ((succ_add m d).symm.trans hd)
        exact ih m ⟨d, hmd⟩ hp
      · exact notNext (he ▸ hp)
      · exact hnot hm
  obtain ⟨n, hp⟩ := h
  exact noneBelow n n (le_refl n) hp

theorem strong_induction (P : Natural → Prop)
    (step : ∀ n, (∀ m, m < n → P m) → P n) (n : Natural) : P n := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨k, hk, least⟩ := exists_least (fun m => ¬ P m) ⟨n, hn⟩
  apply hk
  apply step
  intro m hm
  apply Classical.byContradiction
  intro hnm
  exact hm.2 (le_antisymm hm.1 (least m hnm))

end MathTraverse
