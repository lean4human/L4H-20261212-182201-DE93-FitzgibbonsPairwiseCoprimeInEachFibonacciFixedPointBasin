import Target
import AvoidPrimes

private noncomputable def fibRank (d : ℕ) : ℕ := sInf { j : ℕ | 0 < j ∧ d ∣ Nat.fib j }

private lemma rank_eq_of_least {d n : ℕ} (hn : 0 < n) (hd : d ∣ Nat.fib n)
    (lower : ∀ j, 0 < j → j < n → ¬ d ∣ Nat.fib j) :
    fibRank d = n := by
  refine le_antisymm (Nat.sInf_le ⟨hn, hd⟩) ?_
  change n ≤ sInf {j : ℕ | 0 < j ∧ d ∣ Nat.fib j}
  have nonempty : ({j : ℕ | 0 < j ∧ d ∣ Nat.fib j} : Set ℕ).Nonempty := ⟨n, hn, hd⟩
  apply le_csInf nonempty
  intro j hj
  exact le_of_not_gt (fun hjn => lower j hj.1 hjn hj.2)

private lemma rank_fib {n : ℕ} (hn : 2 < n) : fibRank (Nat.fib n) = n := by
  apply rank_eq_of_least (by omega) (dvd_refl _)
  intro j hj hjn dvd
  have jpos : 0 < Nat.fib j := Nat.fib_pos.mpr hj
  have smaller : Nat.fib j < Nat.fib n := by
    by_cases hj2 : 2 ≤ j
    · exact (Nat.fib_lt_fib hj2).mpr hjn
    · have : j = 1 := by omega
      subst j
      simpa using (Nat.fib_lt_fib (m := 2) (by decide)).mpr hn
  exact (not_le_of_gt smaller) (Nat.le_of_dvd jpos dvd)

private lemma lt_fib {n : ℕ} (hn : 5 < n) : n < Nat.fib n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 6 ≤ n by omega)
  subst n
  induction k with
  | zero => decide
  | succ k ih =>
    have step := Nat.fib_lt_fib_succ (n := 6 + k) (by omega)
    rw [← Nat.add_assoc]
    omega

/-- The fixed-point basin contains an unbounded chain given by iterating Fibonacci numbers. -/
theorem fibBasin_has_unbounded_preimages {x : ℕ} (hx : 5 < x) :
    ∀ bound : ℕ, ∃ n > bound, ∃ k : ℕ, (fibRank^[k]) n = x := by
  have growing (k : ℕ) : x + k ≤ (Nat.fib^[k]) x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have step := lt_fib (n := (Nat.fib^[k]) x) (by omega)
      omega
  have hits (k : ℕ) : (fibRank^[k]) ((Nat.fib^[k]) x) = x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply fibRank, Function.iterate_succ_apply' Nat.fib,
        rank_fib (by have := growing k; omega)]
      exact ih
  intro bound
  exact ⟨(Nat.fib^[bound+1]) x, by have := growing (bound + 1); omega, bound + 1, hits _⟩

private lemma exact_rank_of_large_divisor {n q : ℕ} (hn : 0 < n)
    (divisor : q ∣ Nat.fib n) (large : Nat.fib (n / 2) < q) :
    fibRank q = n := by
  apply rank_eq_of_least hn divisor
  intro j hj hjn earlier
  let g := Nat.gcd n j
  have gcdPos : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have gcdLt : g < n := (Nat.gcd_le_right n hj).trans_lt hjn
  obtain ⟨m, factor⟩ := Nat.gcd_dvd_left n j
  have two : 2 ≤ m := by
    by_contra! small
    interval_cases m <;> simp at factor <;> omega
  have half : g ≤ n / 2 := by
    have h := Nat.mul_le_mul_left g two
    change n = g * m at factor
    omega
  have divides : q ∣ Nat.fib g := by
    change q ∣ Nat.fib (Nat.gcd n j)
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd divisor earlier
  exact (not_le_of_gt large)
    ((Nat.le_of_dvd (Nat.fib_pos.mpr gcdPos) divides).trans (Nat.fib_mono half))

private lemma choose_coprime {x : ℕ} (hx : 5 < x) (d : ℕ) (hd : d ≠ 0) :
    ∃ q : ℕ, 1 < q ∧ Nat.Coprime q d ∧ ∃ k : ℕ, (fibRank^[k]) q = x := by
  obtain ⟨N, sufficient⟩ := FibAvoidPrimes.large_coprime_divisor d hd
  obtain ⟨n, hn, k, hit⟩ := fibBasin_has_unbounded_preimages hx (max N 5)
  have nLarge : 5 < n := (le_max_right _ _).trans_lt hn
  obtain ⟨q, coprime, divisor, inequality⟩ := sufficient n ((le_max_left _ _).trans hn.le)
  have base : 1 ≤ Nat.fib (n / 2) := Nat.fib_pos.mpr (by omega)
  have rank := exact_rank_of_large_divisor (by omega) divisor inequality
  refine ⟨q, base.trans_lt inequality, coprime, k + 1, ?_⟩
  rw [Function.iterate_succ_apply, rank]
  exact hit

theorem wishpool_solution : wishpool_target_prop := by
  classical
  change ∀ x : ℕ, 5 < x → fibRank x = x →
    ∃ S : Set ℕ, S.Infinite ∧
      S ⊆ {n | 0 < n ∧ ∃ k : ℕ, (fibRank^[k]) n = x} ∧ S.Pairwise Nat.Coprime
  intro x hx _
  let candidates (b : ℕ) := choose_coprime hx b.factorial (Nat.factorial_pos b).ne'
  let next (b : ℕ) := (candidates b).choose
  have spec (b : ℕ) :
      1 < next b ∧ (next b).Coprime b.factorial ∧ ∃ k : ℕ, (fibRank^[k]) (next b) = x :=
    (candidates b).choose_spec
  have larger (b : ℕ) : b < next b := by
    by_contra! small
    have divides := Nat.dvd_factorial ((spec b).1.trans' (by decide : 0 < 1)) small
    have isOne : next b = 1 := (spec b).2.1.eq_one_of_dvd divides
    exact (spec b).1.ne' isOne
  let sequence (n : ℕ) := (next^[n + 1]) 0
  have increasing : StrictMono sequence := strictMono_nat_of_lt_succ fun n => by
    change (next^[n + 1]) 0 < (next^[n + 1 + 1]) 0
    rw [Function.iterate_succ_apply' next (n + 1) 0]
    exact larger _
  refine ⟨Set.range sequence, Set.infinite_range_of_injective increasing.injective, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    change 0 < (next^[n + 1]) 0 ∧ ∃ k : ℕ, (fibRank^[k]) ((next^[n + 1]) 0) = x
    rw [Function.iterate_succ_apply']
    exact ⟨(spec _).1.trans' (by decide : 0 < 1), (spec _).2.2⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ distinct
    have different : i ≠ j := fun same => distinct (congrArg sequence same)
    have pair (a b : ℕ) (ab : a < b) : (sequence a).Coprime (sequence b) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      have le : sequence a ≤ sequence k := increasing.monotone (by omega)
      have positive : 0 < sequence a := by
        change 0 < (next^[a + 1]) 0
        rw [Function.iterate_succ_apply']
        exact (spec _).1.trans' (by decide : 0 < 1)
      have dvd := Nat.dvd_factorial positive le
      have coprime := Nat.Coprime.of_dvd_right dvd (spec (sequence k)).2.1
      change (sequence a).Coprime ((next^[k + 1 + 1]) 0)
      rw [Function.iterate_succ_apply' next (k + 1) 0]
      exact coprime.symm
    rcases lt_or_gt_of_ne different with less | greater
    · exact pair i j less
    · exact (pair j i greater).symm
