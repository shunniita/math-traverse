module

public import NaturalRatio

@[expose] public section

namespace MathTraverse

def IsPrime (p : Natural) : Prop := one < p ∧ ∀ d, d ∣ p → d = one ∨ d = p

private theorem ne_zero_of_one_lt {a : Natural} (h : one < a) : a ≠ .zero := by
  intro he
  subst a
  exact succ_ne_zero .zero (le_zero h.1)

theorem exists_prime_divisor {n : Natural} (hn : one < n) : ∃ p, IsPrime p ∧ p ∣ n := by
  have hn0 := ne_zero_of_one_lt hn
  obtain ⟨p, ⟨hd, hp1⟩, least⟩ :=
    exists_least (fun d => d ∣ n ∧ d ≠ one) ⟨n, ⟨one, mul_one n⟩, Ne.symm hn.2⟩
  have hp0 : p ≠ .zero := by
    obtain ⟨k, hk⟩ := hd
    intro he
    rw [he, zero_mul] at hk
    exact hn0 hk.symm
  have hp : one < p :=
    ⟨succ_le_of_lt (show Natural.zero < p from ⟨zero_le p, Ne.symm hp0⟩), Ne.symm hp1⟩
  refine ⟨p, ⟨hp, ?_⟩, hd⟩
  intro d hdp
  by_cases he : d = one
  · exact Or.inl he
  · exact Or.inr (le_antisymm (le_of_dvd hp0 hdp) (least d ⟨dvd_transitive hdp hd, he⟩))

def product : List Natural → Natural
  | [] => one
  | p :: ps => mul p (product ps)

private theorem product_ne_zero (ps : List Natural) (primes : ∀ p ∈ ps, IsPrime p) :
    product ps ≠ .zero := by
  induction ps with
  | nil => exact succ_ne_zero .zero
  | cons p ps ih =>
    exact mul_ne_zero (ne_zero_of_one_lt (primes p List.mem_cons_self).1)
      (ih fun q hq => primes q (List.mem_cons_of_mem p hq))

private theorem dvd_product {p : Natural} {ps : List Natural} (h : p ∈ ps) : p ∣ product ps := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
    rcases List.mem_cons.mp h with he | htail
    · subst q
      exact ⟨product ps, rfl⟩
    · apply dvd_transitive (ih htail)
      exact ⟨q, mul_comm (product ps) q⟩

theorem exists_prime_not_mem (ps : List Natural) (primes : ∀ p ∈ ps, IsPrime p) :
    ∃ p, IsPrime p ∧ p ∉ ps := by
  let n := product ps
  have hn : n ≠ .zero := product_ne_zero ps primes
  have hle := (add_le_add_right_iff .zero n one).mpr (zero_le n)
  change one ≤ .succ n at hle
  have hlt : one < .succ n := ⟨hle, fun h => hn (succ_injective h.symm)⟩
  obtain ⟨p, hp, hd⟩ := exists_prime_divisor hlt
  refine ⟨p, hp, ?_⟩
  intro hm
  have hd' : p ∣ add n one := hd
  have he : p = one := eq_one_of_dvd_one (dvd_of_dvd_sum (dvd_product hm) hd')
  exact hp.1.2 he.symm

theorem prime_dvd_product {p a b : Natural} (hp : IsPrime p) (h : p ∣ mul a b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  have ha0 : a ≠ .zero := by
    intro he
    exact ha ⟨.zero, he.symm⟩
  have hc : Coprime p a := by
    intro d hdp hda
    rcases hp.2 d hdp with h1 | he
    · exact h1
    · exact False.elim (ha (he ▸ hda))
  exact Or.inr (coprime_divisor_of_product (ne_zero_of_one_lt hp.1) ha0 hc h)

theorem exists_prime_factorization (n : Natural) (hn : n ≠ .zero) :
    ∃ ps, (∀ p ∈ ps, IsPrime p) ∧ product ps = n := by
  revert hn
  apply strong_induction (fun n => n ≠ .zero → ∃ ps, (∀ p ∈ ps, IsPrime p) ∧ product ps = n) _ n
  intro n ih hn
  by_cases hone : n = one
  · refine ⟨[], ?_, hone.symm⟩
    intro p hp
    cases hp
  · have hlt : one < n :=
      ⟨succ_le_of_lt (show Natural.zero < n from ⟨zero_le n, Ne.symm hn⟩), Ne.symm hone⟩
    obtain ⟨p, hp, k, hk⟩ := exists_prime_divisor hlt
    have hk0 : k ≠ .zero := by
      intro he
      exact hn (he ▸ hk).symm
    have hl := mul_lt_mul_right hp.1 hk0
    rw [one_mul, hk] at hl
    obtain ⟨ps, primes, he⟩ := ih k hl hk0
    refine ⟨p :: ps, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with heq | htail
      · exact heq.symm ▸ hp
      · exact primes q htail
    · change mul p (product ps) = n
      rw [he, hk]

private theorem prime_mem_of_dvd_product {p : Natural} (hp : IsPrime p) {ps : List Natural}
    (h : p ∣ product ps) (primes : ∀ q ∈ ps, IsPrime q) : p ∈ ps := by
  induction ps with
  | nil => exact False.elim (hp.1.2 (eq_one_of_dvd_one h).symm)
  | cons q qs ih =>
    rcases prime_dvd_product hp h with hq | hqs
    · have hprime := primes q List.mem_cons_self
      rcases hprime.2 p hq with h1 | he
      · exact False.elim (hp.1.2 h1.symm)
      · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem q (ih hqs (fun r hr => primes r (List.mem_cons_of_mem q hr)))

private theorem product_perm {ps qs : List Natural} (h : List.Perm ps qs) :
    product ps = product qs := by
  induction h with
  | nil => rfl
  | cons p _ ih => exact congrArg (mul p) ih
  | swap p q ps =>
    change mul q (mul p (product ps)) = mul p (mul q (product ps))
    rw [← mul_assoc, mul_comm q p, mul_assoc]
  | trans _ _ left right => exact left.trans right

theorem prime_factorization_unique {ps qs : List Natural}
    (left : ∀ p ∈ ps, IsPrime p) (right : ∀ q ∈ qs, IsPrime q)
    (same : product ps = product qs) : List.Perm ps qs := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => exact .nil
    | cons q qs =>
      have hd : q ∣ product (q :: qs) := ⟨product qs, rfl⟩
      rw [← same] at hd
      exact False.elim ((right q List.mem_cons_self).1.2 (eq_one_of_dvd_one hd).symm)
  | cons p ps ih =>
    have hp := left p List.mem_cons_self
    have hdiv : p ∣ product qs := ⟨product ps, same⟩
    obtain ⟨before, after, he⟩ := List.mem_iff_append.mp (prime_mem_of_dvd_product hp hdiv right)
    subst qs
    have perm : List.Perm (before ++ p :: after) (p :: (before ++ after)) := List.perm_middle
    have hproducts := same.trans (product_perm perm)
    change mul p (product ps) = mul p (product (before ++ after)) at hproducts
    rw [mul_comm p (product ps), mul_comm p (product (before ++ after))] at hproducts
    have htail := mul_right_cancel (ne_zero_of_one_lt hp.1) hproducts
    apply (List.Perm.cons p (ih (fun q hq => left q (List.mem_cons_of_mem p hq)) ?_ htail)).trans perm.symm
    intro q hq
    exact right q (perm.mem_iff.mpr (List.mem_cons_of_mem p hq))

end MathTraverse
