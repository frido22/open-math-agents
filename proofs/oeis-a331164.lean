import OMAStatements.S_oeis_a331164
import Mathlib

open Finset OMA.S_oeis_a331164

namespace OMA.FibonacciCalls

lemma child_bounds {m v : ℕ} (h : v ∈ children m) :
    v ≤ m / 2 + 1 ∧ m / 2 ≤ v + 1 := by
  unfold children at h
  split at h
  · simp at h
  · split at h <;> simp only [mem_insert, mem_singleton] at h <;> omega

/-- All arguments at depth `d` lie within two of the same integer. -/
lemma layer_bounds {n d v : ℕ} (h : v ∈ layer n d) :
    v ≤ n / 2 ^ d + 2 ∧ n / 2 ^ d ≤ v + 2 := by
  induction d generalizing v with
  | zero =>
    have hv : v = n := by simpa [layer] using h
    subst v
    simp
  | succ d ih =>
    obtain ⟨m, hm, hv⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hm₁, hm₂⟩ := ih hm
    obtain ⟨hv₁, hv₂⟩ := child_bounds hv
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    omega

lemma expanded_card (n : ℕ) : (expanded n).card ≤ (Nat.log 2 n + 1) * 5 := by
  let window (d : ℕ) := Finset.Icc (n / 2 ^ d - 2) (n / 2 ^ d + 2)
  have cover : expanded n ⊆ (range (Nat.log 2 n + 1)).biUnion window := by
    intro m hm
    obtain ⟨hreach, hbig⟩ := Finset.mem_filter.mp hm
    obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hreach
    obtain ⟨hi, lo⟩ := layer_bounds hd
    have hp : 2 ^ d ≤ n := by
      by_contra! h
      rw [Nat.div_eq_of_lt h] at hi
      omega
    exact Finset.mem_biUnion.mpr ⟨d, mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_log_of_pow_le (by decide) hp)), Finset.mem_Icc.mpr ⟨by omega, hi⟩⟩
  apply (Finset.card_le_card cover).trans
  have hc := Finset.card_biUnion_le_card_mul (range (Nat.log 2 n + 1)) window 5
    (by intro d _; dsimp [window]; rw [Nat.card_Icc]; omega)
  simpa using hc

lemma calls_bound (n : ℕ) : calls n ≤ 1 + 15 * (Nat.log 2 n + 1) := by
  have arity (m : ℕ) : (children m).card ≤ 3 := by
    unfold children
    split
    · simp
    · split
      · exact Finset.card_le_three
      · exact Finset.card_le_two.trans (by decide)
  have hs : (∑ m ∈ expanded n, (children m).card) ≤ (expanded n).card * 3 := by
    simpa using (Finset.sum_le_sum (s := expanded n) (fun m _ => arity m))
  have he := expanded_card n
  unfold calls
  omega

end OMA.FibonacciCalls

theorem OMA.solution : type_of% @OMA.S_oeis_a331164.main := by
  refine Asymptotics.isBigO_iff.mpr ⟨31 / Real.log 2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hpos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hbound : calls n ≤ 31 * Nat.log 2 n := by
    have := OMA.FibonacciCalls.calls_bound n
    omega
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb n 2
  change ‖(calls n : ℝ)‖ ≤ 31 / Real.log 2 * ‖Real.log (n : ℝ)‖
  rw [Real.norm_of_nonneg (show 0 ≤ (calls n : ℝ) by positivity),
    Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
  calc
    (calls n : ℝ) ≤ 31 * (Nat.log 2 n : ℝ) := by exact_mod_cast hbound
    _ ≤ 31 * (Real.log n / Real.log 2) := by linarith
    _ = 31 / Real.log 2 * Real.log n := by ring
