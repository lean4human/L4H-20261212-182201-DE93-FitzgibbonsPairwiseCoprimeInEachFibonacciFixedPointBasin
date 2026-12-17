import FibValuationBound

open Finset Filter Topology

namespace FibAvoidPrimes

private lemma exponential_lower (m : ℕ) : 2 ^ m ≤ Nat.fib (2 * m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have step : Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) =
        Nat.fib (2 * (m + 1) + 2) := by
      simpa only [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega,
        show 2 * m + 2 + 1 = 2 * m + 3 by omega] using
        (Nat.fib_add_two (n := 2 * m + 2)).symm
    rw [pow_succ, ← step]
    have adjacent := Nat.fib_mono (show 2 * m + 2 ≤ 2 * m + 3 by omega)
    omega

private lemma growth (C k : ℕ) (hC : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, C * n ^ k < Nat.fib (n / 2) := by
  let scaledCoefficient := C * 11 ^ k
  have constantPos : 0 < scaledCoefficient := by positivity
  have decay := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  have productDecay : Tendsto
      (fun m : ℕ => (scaledCoefficient : ℝ) * ((m : ℝ) ^ k / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
    simpa using decay.const_mul (scaledCoefficient : ℝ)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (productDecay.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  refine ⟨4 * max 1 M + 4, fun n hn => ?_⟩
  let m := (n - 4) / 4
  have mLarge : max 1 M ≤ m := by dsimp [m]; omega
  have mPos : 1 ≤ m := (le_max_left _ _).trans mLarge
  have eventuallySmall : (scaledCoefficient : ℝ) * ((m : ℝ) ^ k / (2 : ℝ) ^ m) < 1 :=
    hM m ((le_max_right _ _).trans mLarge)
  have realBound : (scaledCoefficient : ℝ) * (m : ℝ) ^ k < (2 : ℝ) ^ m := by
    have hp : 0 < (2 : ℝ) ^ m := by positivity
    rw [← mul_div_assoc] at eventuallySmall
    simpa only [one_mul] using (div_lt_iff₀ hp).mp eventuallySmall
  have localBound : scaledCoefficient * m ^ k < 2 ^ m := by exact_mod_cast realBound
  have nle : n ≤ 11 * m := by dsimp [m] at *; omega
  have half : 2 * m + 2 ≤ n / 2 := by
    have : 4 * m ≤ n - 4 := Nat.mul_div_le _ _
    omega
  calc
    C * n ^ k ≤ C * (11 * m) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nle _)
    _ = scaledCoefficient * m ^ k := by rw [mul_pow]; simp [scaledCoefficient, mul_assoc]
    _ < 2 ^ m := localBound
    _ ≤ Nat.fib (2 * m + 2) := exponential_lower _
    _ ≤ Nat.fib (n / 2) := Nat.fib_mono half

private lemma square_fib_le (n : ℕ) (hn : 2 ≤ n) :
    Nat.fib (n / 2) * Nat.fib (n / 2) ≤ Nat.fib n := by
  let t := n / 2
  have tPos : 0 < t := by dsimp [t]; omega
  have et : t - 1 + 1 = t := by omega
  have small : (t - 1) + (t - 1) + 1 ≤ n := by dsimp [t] at *; omega
  calc
    Nat.fib (n / 2) * Nat.fib (n / 2)
        ≤ Nat.fib (t - 1) * Nat.fib (t - 1) + Nat.fib t * Nat.fib t :=
      Nat.le_add_left _ _
    _ = Nat.fib ((t - 1) + (t - 1) + 1) := by
      rw [Nat.fib_add, et]
    _ ≤ Nat.fib n := Nat.fib_mono small

/-- For sufficiently large (n), there is a divisor of (F_n) that is
coprime to the specified integer and exceeds (F_{lfloor n/2
floor}). -/
theorem large_coprime_divisor (d : ℕ) (hd : d ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ q : ℕ,
      Nat.Coprime q d ∧ q ∣ Nat.fib n ∧ Nat.fib (n / 2) < q := by
  classical
  let primes := d.primeFactors
  have each (p : primes) := FibValuation.index_bound p.val (Nat.prime_of_mem_primeFactors p.property)
  let c (p : ℕ) := if h : p ∈ primes then (each ⟨p, h⟩).choose else 0
  let C := ∏ p ∈ primes, p ^ c p
  have positiveC : 0 < C := Finset.prod_pos
    (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  obtain ⟨N, hN⟩ := growth C primes.card positiveC
  refine ⟨max N 2, fun n hn => ?_⟩
  have nTwo : 2 ≤ n := (le_max_right _ _).trans hn
  have nPos : 0 < n := by omega
  let F := Nat.fib n
  have Fpos : 0 < F := Nat.fib_pos.mpr nPos
  let power (p : ℕ) := p ^ F.factorization p
  let discarded := ∏ p ∈ F.primeFactors.filter (fun p => p ∈ primes), power p
  let q := ∏ p ∈ F.primeFactors.filter (fun p => p ∉ primes), power p
  have split : discarded * q = F := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization Fpos.ne').symm
  have bound : discarded ≤ C * n ^ primes.card := by
    have extend : discarded ≤ ∏ p ∈ primes, power p := by
      apply Finset.prod_le_prod_of_subset_of_one_le (fun p hp => (mem_filter.mp hp).2)
      intro p hp _
      exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    apply extend.trans
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨prime⟩
    have exponent : F.factorization p ≤ c p + padicValNat p n := by
      rw [Nat.factorization_def F prime, show c p = (each ⟨p, hp⟩).choose by simp [c, hp]]
      exact (each ⟨p, hp⟩).choose_spec n nPos
    calc
      power p ≤ p ^ (c p + padicValNat p n) := Nat.pow_le_pow_right prime.pos exponent
      _ = p ^ c p * p ^ padicValNat p n := pow_add _ _ _
      _ ≤ p ^ c p * n := Nat.mul_le_mul_left _
        (Nat.le_of_dvd nPos pow_padicValNat_dvd)
  have qLarge : Nat.fib (n / 2) < q := by
    have discardSmall := bound.trans_lt (hN _ ((le_max_left _ _).trans hn))
    by_contra! qSmall
    have fibPositive : 0 < Nat.fib (n / 2) := Nat.fib_pos.mpr (by omega)
    have productBound : discarded * q < Nat.fib (n / 2) * Nat.fib (n / 2) :=
      (Nat.mul_le_mul_left _ qSmall).trans_lt (Nat.mul_lt_mul_of_pos_right discardSmall fibPositive)
    rw [split] at productBound
    exact (not_lt_of_ge (square_fib_le n nTwo)) productBound
  refine ⟨q, ?_, ⟨discarded, split.symm.trans (mul_comm _ _)⟩, qLarge⟩
  by_contra notCoprime
  obtain ⟨p, pp, pQ, pD⟩ := Nat.Prime.not_coprime_iff_dvd.mp notCoprime
  obtain ⟨s, sm, sp⟩ := (pp.prime.dvd_finsetProd_iff power).mp pQ
  have sp' : p ∣ s := pp.dvd_of_dvd_pow sp
  have ps : p = s := (Nat.prime_dvd_prime_iff_eq pp
    (Nat.prime_of_mem_primeFactors (mem_filter.mp sm).1)).mp sp'
  exact (mem_filter.mp sm).2 (ps ▸ Nat.mem_primeFactors.mpr ⟨pp, pD, hd⟩)

end FibAvoidPrimes
