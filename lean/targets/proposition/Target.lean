import Mathlib

def wishpool_target_prop : Prop :=
  let z : ℕ → ℕ := fun n => sInf {j : ℕ | 0 < j ∧ n ∣ Nat.fib j}
  let basin : ℕ → Set ℕ := fun x => {n | 0 < n ∧ ∃ k : ℕ, (z^[k]) n = x}
  ∀ x : ℕ, 5 < x → z x = x →
    ∃ S : Set ℕ, S.Infinite ∧ S ⊆ basin x ∧ S.Pairwise Nat.Coprime
