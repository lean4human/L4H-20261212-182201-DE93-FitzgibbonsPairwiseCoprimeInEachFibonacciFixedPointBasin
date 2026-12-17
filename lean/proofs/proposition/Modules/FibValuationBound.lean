import FibValuation

namespace FibValuation

private lemma least_dvd_index {p r n : ℕ} (hr : 0 < r) (pAtRank : p ∣ Nat.fib r)
    (minimality : ∀ k, 0 < k → p ∣ Nat.fib k → r ≤ k)
    (pAtIndex : p ∣ Nat.fib n) : r ∣ n := by
  have d : p ∣ Nat.fib (Nat.gcd r n) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd pAtRank pAtIndex
  exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm (Nat.gcd_le_left _ hr)
    (minimality _ (Nat.gcd_pos_of_pos_left _ hr) d))

private lemma mul_index {p r m : ℕ} (prime : p.Prime) (hr : 0 < r) (hm : 0 < m)
    (divides : p ∣ Nat.fib r) (large : 2 < p ∨ p ^ 2 ∣ Nat.fib r) :
    padicValNat p (Nat.fib (r * m)) = padicValNat p (Nat.fib r) + padicValNat p m := by
  have : Fact p.Prime := ⟨prime⟩
  have pPos := prime.pos
  have fiberDvd (k : ℕ) : Nat.fib r ∣ Nat.fib (r * k) :=
    Nat.fib_dvd r _ (dvd_mul_right r k)
  have primePow (a : ℕ) :
      padicValNat p (Nat.fib (r * p ^ a)) = padicValNat p (Nat.fib r) + a := by
    induction a with
    | zero => simp
    | succ a ih =>
      have indexPos : 0 < r * p ^ a := by positivity
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero indexPos.ne'
      have hd := divides.trans (fiberDvd (p ^ a))
      have size := large.imp id (fun h => h.trans (fiberDvd (p ^ a)))
      change r * p ^ a = s + 1 at hs
      rw [hs] at hd size
      have step := prime_step prime hd size
      rw [← hs, ih] at step
      rwa [pow_succ, ← mul_assoc]
  let a := padicValNat p m
  let quotient := m / p ^ a
  have powDiv : p ^ a ∣ m := pow_padicValNat_dvd
  have decomposed : p ^ a * quotient = m := Nat.mul_div_cancel' powDiv
  have noDiv : ¬p ∣ quotient := by
    intro h
    obtain ⟨k, hk⟩ := h
    apply pow_succ_padicValNat_not_dvd (p := p) hm.ne'
    refine ⟨k, ?_⟩
    simpa only [a, hk, pow_succ, mul_assoc] using decomposed.symm
  have firstPos : 0 < r * p ^ a := by positivity
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero firstPos.ne'
  have hd := divides.trans (fiberDvd (p ^ a))
  change r * p ^ a = s + 1 at hs
  rw [hs] at hd
  have stable := coprime_step prime hd noDiv
  rw [← hs, mul_assoc, decomposed, primePow] at stable
  exact stable

private lemma rank_two_min : ∀ j, 0 < j → 2 ∣ Nat.fib j → 3 ≤ j := by
  intro j positive divides
  by_contra! small
  interval_cases j <;> norm_num at divides

private lemma two_bound (n : ℕ) (hn : 0 < n) :
    padicValNat 2 (Nat.fib n) ≤ 3 + padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases divides : 2 ∣ Nat.fib n
  · have multiple := least_dvd_index (by decide : 0 < 3)
      (by decide : 2 ∣ Nat.fib 3) rank_two_min divides
    obtain ⟨m, rfl⟩ := multiple
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h => hn.ne' (by simp [h]))
    by_cases evenM : 2 ∣ m
    · obtain ⟨q, rfl⟩ := evenM
      have hq : 0 < q := Nat.pos_of_ne_zero (fun h => hn.ne' (by simp [h]))
      have eq : 3 * (2 * q) = 6 * q := by ring
      rw [eq, mul_index Nat.prime_two (by decide) hq
        (by decide : 2 ∣ Nat.fib 6) (Or.inr (by decide : 2 ^ 2 ∣ Nat.fib 6))]
      have v : padicValNat 2 (Nat.fib 6) = 3 := by
        rw [show Nat.fib 6 = 2 ^ 3 by decide, padicValNat.prime_pow]
      rw [v, padicValNat.mul (by decide : (6 : ℕ) ≠ 0) hq.ne']
      omega
    · rw [coprime_step Nat.prime_two (r := 2) (by decide) evenM]
      change padicValNat 2 (Nat.fib 3) ≤ 3 + padicValNat 2 (3 * m)
      rw [show Nat.fib 3 = 2 by decide, padicValNat_self]
      omega
  · rw [padicValNat.eq_zero_of_not_dvd divides]
    omega

/-- For a fixed prime, its valuation in (F_n) grows at most as its valuation
in (n), up to an additive bound depending only on the prime. -/
theorem index_bound (p : ℕ) (prime : p.Prime) :
    ∃ c : ℕ, ∀ n : ℕ, 0 < n →
      padicValNat p (Nat.fib n) ≤ c + padicValNat p n := by
  have : Fact p.Prime := ⟨prime⟩
  by_cases pTwo : p = 2
  · subst p
    exact ⟨3, two_bound⟩
  have odd : 2 < p := by have := prime.two_le; omega
  let indices : Set ℕ := {n | 0 < n ∧ p ∣ Nat.fib n}
  by_cases existsRank : indices.Nonempty
  · let r := sInf indices
    have hr : r ∈ indices := Nat.sInf_mem existsRank
    have minimality (k : ℕ) (positive : 0 < k) (d : p ∣ Nat.fib k) : r ≤ k :=
      Nat.sInf_le (show k ∈ indices from ⟨positive, d⟩)
    refine ⟨padicValNat p (Nat.fib r), ?_⟩
    intro n hn
    by_cases divides : p ∣ Nat.fib n
    · obtain ⟨m, rfl⟩ := least_dvd_index hr.1 hr.2 minimality divides
      have hm : 0 < m := Nat.pos_of_ne_zero (fun h => hn.ne' (by simp [h]))
      rw [mul_index prime hr.1 hm hr.2 (Or.inl odd), padicValNat.mul hr.1.ne' hm.ne']
      omega
    · rw [padicValNat.eq_zero_of_not_dvd divides]
      omega
  · refine ⟨0, fun n hn => ?_⟩
    have noDiv : ¬p ∣ Nat.fib n := fun d => existsRank ⟨n, hn, d⟩
    rw [padicValNat.eq_zero_of_not_dvd noDiv]
    omega

end FibValuation
