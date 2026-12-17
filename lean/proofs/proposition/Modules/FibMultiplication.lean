import Mathlib

open Finset
open scoped QuadraticAlgebra

namespace FibMultiplication

private abbrev Ring := QuadraticAlgebra ℕ 1 1
private def phi : Ring := ⟨0, 1⟩

private lemma phi_power_succ (n : ℕ) :
    phi ^ (n + 1) = ⟨Nat.fib n, Nat.fib (n + 1)⟩ := by
  induction n with
  | zero => simp [phi]
  | succ n ih =>
    rw [pow_succ, ih]
    apply QuadraticAlgebra.ext <;>
      simp [phi, Nat.fib_add_two]

private lemma phi_coeff (n : ℕ) : (phi ^ n).im = Nat.fib n := by
  cases n with
  | zero => simp
  | succ n => rw [phi_power_succ]

private def coeff : Ring →+ ℕ where
  toFun x := x.im
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma scalar_split (a b : ℕ) : (⟨a, b⟩ : Ring) = (b : Ring) * phi + (a : Ring) := by
  apply QuadraticAlgebra.ext <;> simp [phi]

private lemma binomial_fib (r m : ℕ) :
    Nat.fib ((r + 1) * m) =
      ∑ j ∈ range (m + 1),
        (Nat.fib (r + 1)) ^ j * (Nat.fib r) ^ (m - j) * m.choose j * Nat.fib j := by
  rw [← phi_coeff, pow_mul]
  change coeff ((phi ^ (r + 1)) ^ m) = _
  rw [phi_power_succ, scalar_split, add_pow, map_sum]
  apply sum_congr rfl
  intro j hj
  dsimp [coeff]
  simp only [mul_pow, ← Nat.cast_pow, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_natCast, phi_coeff, zero_mul, mul_zero,
    add_zero, zero_add, Nat.cast_id]
  ring

/-- The quotient of (F_{(r+1)m}) by (F_{r+1}) has an explicit binomial sum. -/
theorem ratio_formula (r m : ℕ) :
    ∃ q : ℕ, Nat.fib ((r + 1) * m) = Nat.fib (r + 1) *
      (m * (Nat.fib r) ^ (m - 1) + q) ∧
      q = ∑ j ∈ (range (m + 1)).filter (fun j => 2 ≤ j),
        (Nat.fib (r + 1)) ^ (j - 1) * (Nat.fib r) ^ (m - j) * m.choose j * Nat.fib j := by
  let f (j : ℕ) := (Nat.fib (r + 1)) ^ (j - 1) * (Nat.fib r) ^ (m - j) *
    m.choose j * Nat.fib j
  let s := (range (m + 1)).filter (fun j => 2 ≤ j)
  refine ⟨∑ j ∈ s, f j, ?_, rfl⟩
  cases m with
  | zero => simp [s]
  | succ m =>
    rw [binomial_fib]
    let g (j : ℕ) := (Nat.fib (r + 1)) ^ j * (Nat.fib r) ^ (m + 1 - j) *
      (m + 1).choose j * Nat.fib j
    have rangeEq : range (m + 1 + 1) = insert 0 (insert 1 s) := by
      ext j
      simp only [mem_range, mem_insert, s, mem_filter]
      omega
    have notZero : 0 ∉ insert 1 s := by simp [s]
    have notOne : 1 ∉ s := by simp [s]
    change ∑ j ∈ range (m + 1 + 1), g j = _
    rw [rangeEq, sum_insert notZero, sum_insert notOne]
    rw [show g 0 = 0 by simp [g], zero_add]
    rw [Nat.mul_add, mul_sum]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl ?_)
    · simp only [g, Nat.choose_one_right, Nat.fib_one, pow_one, mul_one]
      ring
    · intro j hj
      have hj2 := (mem_filter.mp hj).2
      have hjPow : j = j - 1 + 1 := by omega
      dsimp only [g, f]
      nth_rw 1 [hjPow]
      rw [pow_succ]
      ring

end FibMultiplication
