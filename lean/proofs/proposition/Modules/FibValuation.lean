import FibMultiplication

open Finset

namespace FibValuation

private lemma previous_not_dvd {p r : ℕ} (prime : p.Prime)
    (divides : p ∣ Nat.fib (r + 1)) : ¬ p ∣ Nat.fib r := by
  intro earlier
  have both := Nat.dvd_gcd earlier divides
  simp [Nat.fib_coprime_fib_succ r, prime.ne_one] at both

/-- Multiplying a Fibonacci index by a number coprime to (p) preserves
the valuation at (p), once (p) divides the original Fibonacci number. -/
theorem coprime_step {p r m : ℕ} (prime : p.Prime)
    (divides : p ∣ Nat.fib (r + 1)) (notDivides : ¬ p ∣ m) :
    padicValNat p (Nat.fib ((r + 1) * m)) = padicValNat p (Nat.fib (r + 1)) := by
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨q, equation, sumEq⟩ := FibMultiplication.ratio_formula r m
  have divisible : p ∣ q := by
    rw [sumEq]
    apply dvd_sum
    intro j hj
    have jLarge := (mem_filter.mp hj).2
    have base : p ∣ (Nat.fib (r + 1)) ^ (j - 1) :=
      divides.trans (dvd_pow_self _ (by omega))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left base _) _) _
  have previous := previous_not_dvd prime divides
  have power : ¬ p ∣ Nat.fib r ^ (m - 1) :=
    fun d => previous (prime.dvd_of_dvd_pow d)
  have noDiv : ¬ p ∣ m * Nat.fib r ^ (m - 1) + q := by
    intro h
    have d := Nat.dvd_sub h divisible
    rw [Nat.add_sub_cancel, prime.dvd_mul] at d
    exact d.elim notDivides power
  have factorNonzero : m * Nat.fib r ^ (m - 1) + q ≠ 0 :=
    fun zero => noDiv (zero ▸ dvd_zero _)
  rw [equation, padicValNat.mul (Nat.fib_pos.mpr (by omega)).ne' factorNonzero,
    padicValNat.eq_zero_of_not_dvd noDiv, add_zero]

/-- Multiplying the index by (p) increases the valuation by one when
(p) is odd, or when the initial Fibonacci number is divisible by (p^2). -/
theorem prime_step {p r : ℕ} (prime : p.Prime)
    (divides : p ∣ Nat.fib (r + 1))
    (large : 2 < p ∨ p ^ 2 ∣ Nat.fib (r + 1)) :
    padicValNat p (Nat.fib ((r + 1) * p)) =
      padicValNat p (Nat.fib (r + 1)) + 1 := by
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨q, equation, sumEq⟩ := FibMultiplication.ratio_formula r p
  have divisible : p ^ 2 ∣ q := by
    rw [sumEq]
    apply dvd_sum
    intro j hj
    have jLarge := (mem_filter.mp hj).2
    have jUpper := mem_range.mp (mem_filter.mp hj).1
    apply dvd_mul_of_dvd_left
    by_cases endpoint : j = p
    · subst j
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      rcases large with hp | squareDivides
      · exact pow_dvd_pow_of_dvd_of_le divides (by omega : 2 ≤ p - 1)
      · exact squareDivides.trans (dvd_pow_self _ (by omega : p - 1 ≠ 0))
    · have hb : p ∣ Nat.fib (r + 1) ^ (j - 1) :=
        divides.trans (dvd_pow_self _ (by omega))
      have hc : p ∣ p.choose j := prime.dvd_choose_self (by omega) (by omega)
      rw [pow_two, mul_assoc]
      exact mul_dvd_mul hb (dvd_mul_of_dvd_right hc _)
  obtain ⟨t, ht⟩ := divisible
  rw [ht] at equation
  have factorEq : p * Nat.fib r ^ (p - 1) + p ^ 2 * t =
      p * (Nat.fib r ^ (p - 1) + p * t) := by ring
  rw [factorEq] at equation
  have noDiv : ¬p ∣ Nat.fib r ^ (p - 1) + p * t := by
    intro h
    have d := Nat.dvd_sub h (dvd_mul_right p t)
    rw [Nat.add_sub_cancel] at d
    exact previous_not_dvd prime divides (prime.dvd_of_dvd_pow d)
  have factorNonzero : Nat.fib r ^ (p - 1) + p * t ≠ 0 :=
    fun zero => noDiv (zero ▸ dvd_zero _)
  rw [equation, padicValNat.mul (Nat.fib_pos.mpr (by omega)).ne'
    (mul_ne_zero prime.ne_zero factorNonzero), padicValNat.mul prime.ne_zero factorNonzero,
    padicValNat_self, padicValNat.eq_zero_of_not_dvd noDiv, add_zero]

end FibValuation
