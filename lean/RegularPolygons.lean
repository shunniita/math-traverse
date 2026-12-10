module

public import ConstructibleArithmetic
public import QuadraticGalois
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Fermat
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section
namespace MathTraverse.RegularPolygons

open ConstructibleArithmetic ConstructiblePoints GeometricConstructions IntermediateField SquareRootCoordinates
open scoped BigOperators

private theorem unit_root_coordinates (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / n) =
      (Real.cos (2 * Real.pi / n) : ℂ) + Real.sin (2 * Real.pi / n) * Complex.I := by
  let θ := 2 * Real.pi / n
  rw [show (2 * Real.pi * Complex.I / n : ℂ) = (θ : ℂ) * Complex.I by push_cast [θ]; ring]
  simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (θ : ℂ)

theorem totient_dvd_power_of_two_of_constructed_unit_vertex {known : List Point} (construction : Constructed known)
    {n : ℕ} (hn : 0 < n) (member : (Real.cos (2 * Real.pi / n), Real.sin (2 * Real.pi / n)) ∈ known) :
    ∃ k : ℕ, n.totient ∣ 2 ^ k := by
  obtain ⟨F, k, rank, all⟩ := constructed_points_share_power_of_two_field construction
  let embed : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  let C := F.map embed
  have complexRank : Module.finrank ℚ C = 2 ^ k := (F.equivMap embed).toLinearEquiv.finrank_eq.symm.trans rank
  have imaginarySquare : Complex.I ^ 2 ∈ C := by rw [Complex.I_sq]; exact neg_mem (one_mem C)
  obtain ⟨j, newRank⟩ := adjoining_square_root_preserves_power_of_two_degree C imaginarySquare complexRank
  let G := (C⟮Complex.I⟯).restrictScalars ℚ
  have extend : C ≤ G := fun z hz => IntermediateField.algebraMap_mem C⟮Complex.I⟯ (⟨z, hz⟩ : C)
  let θ := 2 * Real.pi / n
  have coords := all (Real.cos θ, Real.sin θ) member
  have realPart : (Real.cos θ : ℂ) ∈ G := extend ((F.map_mem_map embed).mpr coords.1)
  have imaginaryPart : (Real.sin θ : ℂ) ∈ G := extend ((F.map_mem_map embed).mpr coords.2)
  have rootMember : Complex.exp (2 * Real.pi * Complex.I / n) ∈ G := by
    rw [unit_root_coordinates]
    exact add_mem realPart (mul_mem imaginaryPart (mem_adjoin_simple_self C Complex.I))
  have primitive := Complex.isPrimitiveRoot_exp n hn.ne'
  have divides := finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr rootMember)
  rw [adjoin.finrank ((primitive.isIntegral hn).tower_top (A := ℚ)), ← Polynomial.cyclotomic_eq_minpoly_rat primitive hn,
    Polynomial.natDegree_cyclotomic, newRank] at divides
  exact ⟨j, divides⟩

private theorem not_dvd_two_pow {p : ℕ} (prime : p.Prime) (oddPrime : p ≠ 2) (k : ℕ) : ¬ p ∣ 2 ^ k := by
  intro divides
  exact oddPrime (((Nat.dvd_prime Nat.prime_two).mp (prime.dvd_of_dvd_pow divides)).resolve_left prime.ne_one)

private theorem prime_power_plus_one_is_fermat {m : ℕ} (positive : m ≠ 0) (prime : Nat.Prime (2 ^ m + 1)) :
    ∃ j, 2 ^ m + 1 = Nat.fermatNumber j := by
  have allTwo {q : ℕ} (hq : q.Prime) (divides : q ∣ m) : q = 2 := by
    by_contra oddPrime
    obtain ⟨r, hr⟩ := divides
    have rPositive : 0 < r := by
      by_contra! zero
      exact positive (by rw [hr, show r = 0 by omega, mul_zero])
    have smaller : r < m := by
      rw [hr]
      simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt rPositive
    have factor : 2 ^ r + 1 ∣ 2 ^ m + 1 := by
      rw [hr, mul_comm q r, pow_mul]
      simpa using (hq.odd_of_ne_two oddPrime).nat_add_dvd_pow_add_pow (x := 2 ^ r) (y := 1)
    have less : 2 ^ r + 1 < 2 ^ m + 1 := Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide) smaller) _
    have greater : 1 < 2 ^ r + 1 := Nat.lt_add_of_pos_left (by positivity)
    exact ((Nat.dvd_prime prime).mp factor).elim (Ne.symm greater.ne) less.ne
  exact ⟨_, congrArg (fun j : ℕ => 2 ^ j + 1) (Nat.eq_prime_pow_of_unique_prime_dvd positive allTwo)⟩

private theorem odd_prime_divisor_is_fermat {n p k : ℕ} (rank : n.totient ∣ 2 ^ k)
    (prime : p.Prime) (oddPrime : p ≠ 2) (divides : p ∣ n) : ∃ j, p = Nat.fermatNumber j := by
  have totientDivides := (Nat.totient_dvd_of_dvd divides).trans rank
  rw [Nat.totient_prime prime] at totientDivides
  obtain ⟨m, _, exponent⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp totientDivides
  have form : p = 2 ^ m + 1 := by have := prime.two_le; omega
  have mNonzero : m ≠ 0 := by
    intro zero
    exact oddPrime (by simpa [zero] using form)
  obtain ⟨j, fermat⟩ := prime_power_plus_one_is_fermat mNonzero (form ▸ prime)
  exact ⟨j, form.trans fermat⟩

private theorem odd_prime_square_not_dvd_of_totient {n p k : ℕ} (rank : n.totient ∣ 2 ^ k)
    (prime : p.Prime) (oddPrime : p ≠ 2) : ¬ p ^ 2 ∣ n := by
  intro square
  have totientDivides := (Nat.totient_dvd_of_dvd square).trans rank
  rw [show (2 : ℕ) = 1 + 1 by decide, Nat.totient_prime_pow_succ prime, pow_one] at totientDivides
  exact not_dvd_two_pow prime oddPrime k ((dvd_mul_right p (p - 1)).trans totientDivides)

theorem fermat_factorization_of_constructed_unit_vertex {known : List Point} (construction : Constructed known)
    {n : ℕ} (hn : 0 < n) (member : (Real.cos (2 * Real.pi / n), Real.sin (2 * Real.pi / n)) ∈ known) :
    ∃ (a : ℕ) (primes : Finset ℕ), n = 2 ^ a * ∏ p ∈ primes, p ∧
      ∀ p ∈ primes, p.Prime ∧ ∃ j, p = Nat.fermatNumber j := by
  obtain ⟨k, rank⟩ := totient_dvd_power_of_two_of_constructed_unit_vertex construction hn member
  let primes := n.primeFactors.erase 2
  have factors {p : ℕ} (hp : p ∈ primes) : p ≠ 2 ∧ p ∈ n.primeFactors := Finset.mem_erase.mp hp
  have once {p : ℕ} (hp : p ∈ primes) : n.factorization p = 1 := by
    obtain ⟨oddPrime, factor⟩ := factors hp
    have prime := Nat.prime_of_mem_primeFactors factor
    have nonzero : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp factor
    have noSquare := odd_prime_square_not_dvd_of_totient rank prime oddPrime
    have underTwo : ¬ 2 ≤ n.factorization p := fun atLeast =>
      noSquare ((prime.pow_dvd_iff_le_factorization hn.ne').mpr atLeast)
    omega
  refine ⟨n.factorization 2, primes, ?_, ?_⟩
  · have factorization : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := Nat.prod_factorization_pow_eq_self hn.ne'
    have oddPart : (∏ p ∈ primes, p ^ n.factorization p) = ∏ p ∈ primes, p :=
      Finset.prod_congr rfl (fun p hp => by rw [once hp, pow_one])
    by_cases hasTwo : 2 ∈ n.primeFactors
    · rw [← oddPart, Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) hasTwo, factorization]
    · have exponentZero : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp hasTwo
      have primesAll : primes = n.primeFactors := Finset.erase_eq_of_notMem hasTwo
      rw [← oddPart, primesAll, exponentZero, pow_zero, one_mul, factorization]
  · intro p hp
    obtain ⟨oddPrime, factor⟩ := factors hp
    have prime := Nat.prime_of_mem_primeFactors factor
    exact ⟨prime, odd_prime_divisor_is_fermat rank prime oddPrime (Nat.dvd_of_mem_primeFactors factor)⟩

private theorem totient_of_fermat_factorization (a : ℕ) (primes : Finset ℕ)
    (fermat : ∀ p ∈ primes, p.Prime ∧ ∃ j, p = Nat.fermatNumber j) :
    ∃ k : ℕ, (2 ^ a * ∏ p ∈ primes, p).totient = 2 ^ k := by
  have productPower (s : Finset ℕ) (eligible : ∀ p ∈ s, p.Prime ∧ ∃ j, p = Nat.fermatNumber j) :
      ∃ k : ℕ, (∏ p ∈ s, p).totient = 2 ^ k := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert p s fresh ih =>
        obtain ⟨prime, j, form⟩ := eligible p (Finset.mem_insert_self _ _)
        obtain ⟨k, product⟩ := ih (fun q hq => eligible q (Finset.mem_insert_of_mem hq))
        have coprime : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
          prime.coprime_iff_not_dvd.mpr fun divides => by
            have qPrime := (eligible q (Finset.mem_insert_of_mem hq)).1
            have eq := ((Nat.dvd_prime qPrime).mp divides).resolve_left prime.ne_one
            exact fresh (eq.symm ▸ hq)
        refine ⟨2 ^ j + k, ?_⟩
        rw [Finset.prod_insert fresh, Nat.totient_mul coprime, Nat.totient_prime prime, product,
          form, Nat.fermatNumber, Nat.add_sub_cancel, pow_add]
  obtain ⟨j, oddProduct⟩ := productPower primes fermat
  have coprime : (2 ^ a : ℕ).Coprime (∏ p ∈ primes, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨_, k, form⟩ := fermat p hp
    exact Nat.coprime_two_left.mpr (form.symm ▸ Nat.odd_fermatNumber k)
  have twoPower : ∃ b : ℕ, (2 ^ a).totient = 2 ^ b := by
    cases a with
    | zero => exact ⟨0, by simp⟩
    | succ b => exact ⟨b, by simp [Nat.totient_prime_pow_succ Nat.prime_two]⟩
  obtain ⟨b, rank⟩ := twoPower
  exact ⟨b + j, by rw [Nat.totient_mul coprime, rank, oddProduct, pow_add]⟩

theorem square_root_coordinates_of_totient_power {n k : ℕ} (hn : 0 < n) (rank : n.totient = 2 ^ k) :
    SquareRootCoordinate (Real.cos (2 * Real.pi / n)) ∧ SquareRootCoordinate (Real.sin (2 * Real.pi / n)) := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  let K := ℚ⟮ζ⟯
  have primitive : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  let : NeZero n := ⟨hn.ne'⟩
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional ((primitive.isIntegral hn).tower_top (A := ℚ))
  let : IsCyclotomicExtension {n} ℚ K := primitive.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have fieldRank : Module.finrank ℚ K = 2 ^ k := by
    rw [adjoin.finrank ((primitive.isIntegral hn).tower_top (A := ℚ)), ← Polynomial.cyclotomic_eq_minpoly_rat primitive hn,
      Polynomial.natDegree_cyclotomic, rank]
  have coordinates := QuadraticGalois.galois_power_of_two_range K.val fieldRank complexCoordinates_square_root_closed
    (⟨ζ, mem_adjoin_simple_self ℚ ζ⟩ : K)
  change ζ.re ∈ realCoordinates ∧ ζ.im ∈ realCoordinates at coordinates
  simp only [ζ, unit_root_coordinates, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add,
    add_zero] at coordinates
  exact coordinates

theorem fermat_factorization_gives_square_root_coordinates {n a : ℕ} {primes : Finset ℕ} (hn : 0 < n)
    (factorization : n = 2 ^ a * ∏ p ∈ primes, p)
    (fermat : ∀ p ∈ primes, p.Prime ∧ ∃ j, p = Nat.fermatNumber j) :
    SquareRootCoordinate (Real.cos (2 * Real.pi / n)) ∧ SquareRootCoordinate (Real.sin (2 * Real.pi / n)) := by
  obtain ⟨k, rank⟩ := totient_of_fermat_factorization a primes fermat
  exact square_root_coordinates_of_totient_power hn (factorization.symm ▸ rank)

theorem regular_heptadecagon_square_root_coordinates :
    SquareRootCoordinate (Real.cos (2 * Real.pi / 17)) ∧ SquareRootCoordinate (Real.sin (2 * Real.pi / 17)) :=
  square_root_coordinates_of_totient_power (k := 4) (by decide)
    (by rw [Nat.totient_prime (by decide : Nat.Prime 17)]; decide)

noncomputable def unitPolygonVertex (n k : ℕ) : Point :=
  (Real.cos ((k : ℝ) * (2 * Real.pi / n)), Real.sin ((k : ℝ) * (2 * Real.pi / n)))

private theorem unitPolygonVertex_is_constructible {n : ℕ}
    (coordinates : SquareRootCoordinate (Real.cos (2 * Real.pi / n)) ∧ SquareRootCoordinate (Real.sin (2 * Real.pi / n)))
    (k : ℕ) : ConstructiblePoint (unitPolygonVertex n k) := by
  let θ := 2 * Real.pi / n
  let ζ := Complex.exp ((θ : ℂ) * Complex.I)
  have ζCoordinates : ζ ∈ complexCoordinates := by
    rw [show ζ = (Real.cos θ : ℂ) + Real.sin θ * Complex.I by
      simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (θ : ℂ)]
    change ((Real.cos θ : ℂ) + Real.sin θ * Complex.I).re ∈ realCoordinates ∧
      ((Real.cos θ : ℂ) + Real.sin θ * Complex.I).im ∈ realCoordinates
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
    exact coordinates
  have power : ζ ^ k ∈ complexCoordinates := pow_mem ζCoordinates k
  have formula : ζ ^ k = (Real.cos (k * θ) : ℂ) + Real.sin (k * θ) * Complex.I := by
    dsimp only [ζ]
    rw [← Complex.exp_natCast_mul, show (k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (((k : ℝ) * θ : ℝ) : ℂ)
  rw [formula] at power
  have result : SquareRootCoordinate (Real.cos (k * θ)) ∧ SquareRootCoordinate (Real.sin (k * θ)) := by
    change ((Real.cos (k * θ) : ℂ) + Real.sin (k * θ) * Complex.I).re ∈ realCoordinates ∧
      ((Real.cos (k * θ) : ℂ) + Real.sin (k * θ) * Complex.I).im ∈ realCoordinates at power
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero] at power
    exact power
  exact construct_point_from_square_root_coordinates result.1 result.2

theorem regular_polygon_constructible_iff {n : ℕ} (hn : 3 ≤ n) :
    (∃ known : List Point, Constructed known ∧ ∀ k : Fin n, unitPolygonVertex n k ∈ known) ↔
      ∃ (a : ℕ) (primes : Finset ℕ), n = 2 ^ a * ∏ p ∈ primes, p ∧
        ∀ p ∈ primes, p.Prime ∧ ∃ j, p = Nat.fermatNumber j := by
  constructor
  · rintro ⟨known, construction, vertices⟩
    have first := vertices ⟨1, by omega⟩
    exact fermat_factorization_of_constructed_unit_vertex construction (by omega) (by
      simpa [unitPolygonVertex] using first)
  · rintro ⟨a, primes, degree, fermat⟩
    have coordinates := fermat_factorization_gives_square_root_coordinates (by omega) degree fermat
    let points := List.ofFn (fun k : Fin n => unitPolygonVertex n k)
    have available : ∀ p ∈ points, ConstructiblePoint p := by
      intro p hp
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
      exact unitPolygonVertex_is_constructible coordinates k
    obtain ⟨known, construction, includes⟩ := collect_constructible_points points available
    exact ⟨known, construction, fun k => includes (List.mem_ofFn.mpr ⟨k, rfl⟩)⟩

theorem regular_heptadecagon_constructible :
    ∃ known : List Point, Constructed known ∧ ∀ k : Fin 17, unitPolygonVertex 17 k ∈ known := by
  apply (regular_polygon_constructible_iff (n := 17) (by decide)).mpr
  refine ⟨0, {17}, by simp, ?_⟩
  intro p hp
  have eq : p = 17 := Finset.mem_singleton.mp hp
  exact ⟨eq ▸ (by decide : Nat.Prime 17), 2, eq.trans Nat.fermatNumber_two.symm⟩

theorem sixty_degree_trisection_ray_nonconstructible {r : ℝ} (nonzero : r ≠ 0) :
    ¬ ConstructiblePoint (r * Real.cos (Real.pi / 9), r * Real.sin (Real.pi / 9)) := by
  intro ray
  obtain ⟨_, construction, member⟩ := unit_direction_of_constructed_ray
    (by rw [add_comm, Real.sin_sq_add_cos_sq]) nonzero ray
  exact cannot_construct_trisection_point construction member rfl

theorem regular_heptagon_nonconstructible {known : List Point} (construction : Constructed known) :
    (Real.cos (2 * Real.pi / 7), Real.sin (2 * Real.pi / 7)) ∉ known := by
  intro vertex
  obtain ⟨k, divides⟩ := totient_dvd_power_of_two_of_constructed_unit_vertex construction (n := 7) (by decide) vertex
  rw [Nat.totient_prime (by decide : Nat.Prime 7)] at divides
  exact not_dvd_two_pow (by decide : Nat.Prime 3) (by decide) k (dvd_trans (by decide) divides)

theorem regular_nonagon_nonconstructible {known : List Point} (construction : Constructed known) :
    (Real.cos (2 * Real.pi / 9), Real.sin (2 * Real.pi / 9)) ∉ known := by
  intro vertex
  obtain ⟨k, divides⟩ := totient_dvd_power_of_two_of_constructed_unit_vertex construction (n := 9) (by decide) vertex
  rw [show (9 : ℕ) = 3 ^ 2 by decide, Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide)] at divides
  exact not_dvd_two_pow (by decide : Nat.Prime 3) (by decide) k (dvd_trans (by decide) divides)

theorem regular_hendecagon_nonconstructible {known : List Point} (construction : Constructed known) :
    (Real.cos (2 * Real.pi / 11), Real.sin (2 * Real.pi / 11)) ∉ known := by
  intro vertex
  obtain ⟨k, divides⟩ := totient_dvd_power_of_two_of_constructed_unit_vertex construction (n := 11) (by decide) vertex
  rw [Nat.totient_prime (by decide : Nat.Prime 11)] at divides
  exact not_dvd_two_pow (by decide : Nat.Prime 5) (by decide) k (dvd_trans (by decide) divides)

end MathTraverse.RegularPolygons
