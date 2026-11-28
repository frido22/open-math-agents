import OMAStatements.S_oeis_a258369

/-!
Mikhail Kurkov conjectured in A258369 that the sequence is the inverse binomial transform
of A005649. In the basis `k! S(n,k)`, adding the previous weight corresponds to a
binomial transform. We identify its inverse using iterated forward differences.
-/

namespace OMA.KurkovTransform

open Finset OMA.S_oeis_a258369

private def basis (n k : ℕ) : ℤ := (k.factorial : ℤ) * (Nat.stirlingSecond n k : ℤ)
private def shiftedBasis (n k : ℕ) : ℤ := (k.factorial : ℤ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℤ)
private def weightedSum (w : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), basis n k * w k
private def prev (w : ℕ → ℤ) : ℕ → ℤ | 0 => 0 | k + 1 => w k
private def addPrev (w : ℕ → ℤ) (k : ℕ) : ℤ := w k + prev w k
private def stepWeight (w : ℕ → ℤ) (k : ℕ) : ℤ := k * w k + (k + 1 : ℤ) * w (k + 1)

private lemma shiftedBasis_eq (n k : ℕ) : shiftedBasis n k = basis n (k + 1) + basis n k := by
  simp [shiftedBasis, basis, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
  ring

private lemma shift (w : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1), basis n (k + 1) * w k = ∑ k ∈ range (n + 1), basis n k * prev w k := by
  rw [sum_range_succ, sum_range_succ' (fun k => basis n k * prev w k)]
  simp [prev, basis, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]

private lemma weighted_shiftedBasis (w : ℕ → ℤ) (n : ℕ) : ∑ k ∈ range (n + 1), shiftedBasis n k * w k = weightedSum (addPrev w) n := by
  simp only [shiftedBasis_eq, add_mul, weightedSum, addPrev, mul_add, sum_add_distrib, shift]
  exact add_comm ..

private lemma weightedSum_succ (w : ℕ → ℤ) (n : ℕ) : weightedSum w (n + 1) = weightedSum (stepWeight w) n := by
  let u := fun k : ℕ => (k + 1 : ℤ) * w (k + 1)
  have eu : addPrev u = stepWeight w := by
    funext k
    cases k <;> simp [u, addPrev, prev, stepWeight]
    ring
  calc
    weightedSum w (n + 1) = ∑ k ∈ range (n + 1), shiftedBasis n k * u k := by
      unfold weightedSum
      rw [sum_range_succ' (fun k => basis (n + 1) k * w k)]
      simp only [basis, Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      apply sum_congr rfl
      intro k _
      simp [shiftedBasis, u, Nat.factorial_succ]
      ring
    _ = weightedSum (stepWeight w) n := by rw [weighted_shiftedBasis, eu]

/-- Taking one forward difference advances the original weights by one Stirling step. -/
private lemma difference (w : ℕ → ℤ) : fwdDiff 1 (weightedSum (addPrev w)) = weightedSum (addPrev (stepWeight w)) := by
  funext n
  change weightedSum (addPrev w) (n + 1) - weightedSum (addPrev w) n = _
  rw [weightedSum_succ]
  simp only [weightedSum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [← mul_sub]
  congr 1
  cases k with
  | zero => simp [stepWeight, addPrev, prev]
  | succ k => cases k <;> simp [stepWeight, addPrev, prev] <;> ring

private lemma differences (w : ℕ → ℤ) (n : ℕ) : ((fwdDiff 1)^[n] (weightedSum (addPrev w))) 0 = weightedSum w n := by
  induction n generalizing w with
  | zero => simp [weightedSum, basis, addPrev, prev]
  | succ n ih => rw [Function.iterate_succ_apply, difference, ih, weightedSum_succ]

private def evenWeight (k : ℕ) : ℤ := (-1 : ℤ) ^ k * a027656 k
private def halfWeight (k : ℕ) : ℤ := ↑(k / 2) + 1

private lemma evenWeight_even (a : ℕ) : evenWeight (2 * a) = (a : ℤ) + 1 := by
  simp [evenWeight, a027656, pow_mul]

private lemma evenWeight_odd (a : ℕ) : evenWeight (2 * a + 1) = 0 := by
  simp [evenWeight, a027656]

/-- The gaps between successive nonzero weights disappear after adding the previous weight. -/
private lemma half_of_even : addPrev evenWeight = halfWeight := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' k
    · simp [addPrev, prev, evenWeight_even, evenWeight_odd, halfWeight]
      omega
    · change evenWeight (2 * a + 1 + 1) + evenWeight (2 * a + 1) = halfWeight (2 * a + 1 + 1)
      rw [show (2 * a + 1)+1 = 2 * (a + 1) by omega]
      simp [evenWeight_even, evenWeight_odd, halfWeight]

private lemma addPrev_half : addPrev halfWeight = fun k : ℕ => (↑k : ℤ) + 1 := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    simp [addPrev, prev, halfWeight]
    omega

private lemma left_value (n : ℕ) : a258369 n = weightedSum halfWeight n := by
  rw [← half_of_even, ← weighted_shiftedBasis]
  unfold a258369
  apply sum_congr rfl
  intro k _
  simp only [shiftedBasis, evenWeight]
  ring

private lemma right_value : a005649 = weightedSum (addPrev halfWeight) := by
  funext n
  rw [addPrev_half]
  unfold a005649 weightedSum
  apply sum_congr rfl
  intro k _
  simp [basis, Nat.factorial_succ]
  ring

end OMA.KurkovTransform

open OMA.KurkovTransform OMA.S_oeis_a258369

theorem OMA.solution : type_of% @OMA.S_oeis_a258369.main := by
  intro n
  rw [left_value, ← differences, ← right_value, fwdDiff_iter_eq_sum_shift]
  simp
