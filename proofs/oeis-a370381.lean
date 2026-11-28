import OMAStatements.S_oeis_a370381
import Mathlib

open Finset OMA.S_oeis_a370381

namespace OMA.Kurkov

/-- Apply the array recurrence to the initial row indexed by `x`. -/
def moment : ℕ → ℕ → ℕ → ℕ
  | 0, x, k => x ^ (k + 1)
  | n + 1, x, k => ∑ j ∈ range (k + 2), (k + 2).choose (j + 1) * moment n x j

lemma moment_one (n k : ℕ) : moment n 1 k = entry n k := by
  induction n generalizing k with
  | zero => simp [moment, entry]
  | succ n ih => simp only [moment, entry, ih]

/-- The binomial theorem shifts the parameter of the initial row by one. -/
lemma shift (n x k : ℕ) :
    moment (n + 1) x k + moment n 1 k = (x + 1) * moment n (x + 1) k := by
  induction n generalizing k with
  | zero =>
    have h := add_pow x 1 (k + 2)
    rw [Finset.sum_range_succ'] at h
    simpa [moment, pow_succ' (x + 1) (k + 1), Nat.mul_comm] using h.symm
  | succ n ih =>
    change (∑ j ∈ range (k + 2), _ * moment (n + 1) x j) +
      (∑ j ∈ range (k + 2), _ * moment n 1 j) =
      (x + 1) * ∑ j ∈ range (k + 2), _ * moment n (x + 1) j
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Nat.mul_add, ih]
    ring

/-- Multiply successive shifts by factorials to make the intermediate moments cancel. -/
lemma telescope (n t : ℕ) (ht : t ≤ n) :
    moment n 1 0 + ∑ j ∈ range t, (j + 1).factorial * moment (n - 1 - j) 1 0 =
      (t + 1).factorial * moment (n - t) (t + 1) 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc, ih (by omega)]
    rw [show n - t = (n - (t + 1)) + 1 by omega,
      show n - 1 - t = n - (t + 1) by omega, ← Nat.mul_add, shift,
      Nat.factorial_succ (t + 1)]
    ring

lemma column (n : ℕ) : moment n 1 0 = connected (n + 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ht := telescope n n (le_refl n)
    simp only [Nat.sub_self, moment, zero_add, pow_one] at ht
    rw [connected, Finset.sum_range_succ]
    have hs : (∑ j ∈ range n, (j + 1).factorial * connected (n + 1 - j)) =
        ∑ j ∈ range n, (j + 1).factorial * moment (n - 1 - j) 1 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show n + 1 - j = (n - 1 - j) + 2 by omega, ← ih _ (by omega)]
    rw [hs, show n + 1 - n = 1 by omega, show connected 1 = 1 by simp [connected],
      Nat.mul_one, Nat.factorial_succ (n + 1)]
    have he : (n + 1 + 1) * (n + 1).factorial =
        (n + 1).factorial * (n + 1) + (n + 1).factorial := by ring
    omega

end OMA.Kurkov

theorem OMA.solution : type_of% @OMA.S_oeis_a370381.main := by
  intro n
  rw [← OMA.Kurkov.moment_one]
  exact OMA.Kurkov.column n
