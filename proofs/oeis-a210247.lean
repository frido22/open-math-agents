import OMAStatements.S_oeis_a210247

/-!
Robert Israel gave the counterexample 578, 606 in the OEIS entry in 2018.
At both exponents we certify a negative even partial sum by integer arithmetic.
Each subsequent pair contributes a nonpositive amount.

For the separate nonvanishing question in the same OEIS entry, finite differences
show that the normalized value is an integer congruent to (-1)^n modulo 3.
Source: https://oeis.org/A210247 and https://mathoverflow.net/q/309945
-/

open OMA.S_oeis_a210247

namespace OMA.PolylogSigns

private lemma summable_terms (n : ℕ) : Summable (fun j => term n (j+1)) := by
  apply (summable_nat_add_iff (f := term n) 1).mpr
  exact summable_pow_mul_geometric_of_norm_lt_one n (by norm_num [Real.norm_eq_abs])

/-- Numerator of the partial sum after putting all terms over 3^k. -/
private def numerator (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => 3 * numerator n k + (-1)^(k+1) * ((k+1 : ℕ) : ℤ)^n

private lemma scale_term (n k : ℕ) :
    term n k * (3 : ℝ)^k = (((-1 : ℤ)^k * (k : ℤ)^n : ℤ) : ℝ) := by
  unfold term
  push_cast
  rw [mul_assoc, ← mul_pow]
  norm_num
  ring

private lemma scale_prefix (n K : ℕ) :
    (∑ j ∈ Finset.range K, term n (j+1)) * (3 : ℝ)^K = (numerator n K : ℝ) := by
  induction K with
  | zero => simp [numerator]
  | succ K ih =>
    rw [Finset.sum_range_succ, add_mul, scale_term, pow_succ, ← mul_assoc, ih]
    simp only [numerator, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring

/-- Bernoulli's inequality controls the growth of the numerator after k ≥ 2n. -/
private lemma growth (n k : ℕ) (h : 2*n ≤ k) :
    ((k : ℝ)+1)^n ≤ 2*(k : ℝ)^n := by
  have hk : 0 < (k : ℝ)+1 := by positivity
  have hx : -1 ≤ (k : ℝ)/((k : ℝ)+1) := le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)
  have hb := one_add_mul_sub_le_pow hx n
  have sub : (k : ℝ)/((k : ℝ)+1)-1 = -(1 / ((k : ℝ)+1)) := by field_simp; ring
  rw [sub, div_pow] at hb
  have hn : (2 : ℝ)*n ≤ k := by exact_mod_cast h
  have bound : (n : ℝ)/((k : ℝ)+1) ≤ 1/2 := (div_le_iff₀ hk).mpr (by linarith)
  have half : (1/2 : ℝ) ≤ (k : ℝ)^n / ((k : ℝ)+1)^n := calc
    _ ≤ 1 - (n : ℝ)/((k : ℝ)+1) := by linarith
    _ = 1 + (n : ℝ) * -(1 / ((k : ℝ)+1)) := by ring
    _ ≤ _ := hb
  have := (le_div_iff₀ (pow_pos hk n)).mp half
  linarith

private lemma pair_nonpos (n k : ℕ) (odd : Odd k) (h : 2*n ≤ k) :
    term n k + term n (k+1) ≤ 0 := by
  have signed : (-1/3 : ℝ)^k = -(1/3 : ℝ)^k := by
    rw [show (-1/3 : ℝ) = -(1/3 : ℝ) by norm_num, odd.neg_pow]
  calc
    _ = (1/3 : ℝ)^k / 3 * (((k : ℝ)+1)^n - 3*(k : ℝ)^n) := by
      simp only [term, Nat.cast_add, Nat.cast_one, pow_succ (-1/3 : ℝ), signed]
      ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith [growth n k h, show 0 ≤ (k : ℝ)^n by positivity])

private lemma negative_of_prefix (n m : ℕ) (hn : n ≤ m) (hnum : numerator n (2*m) < 0) :
    polylog n < 0 := by
  let f (j : ℕ) := term n (j+2*m+1)
  have hs := summable_terms n
  have hf : Summable f := (summable_nat_add_iff (f := fun j => term n (j+1)) (2*m)).mpr hs
  have he : Summable fun j => f (2*j) :=
    hf.comp_injective (show Function.Injective (fun j : ℕ => 2*j) by intro a b e; dsimp at e; omega)
  have ho : Summable fun j => f (2*j+1) :=
    hf.comp_injective (show Function.Injective (fun j : ℕ => 2*j+1) by intro a b e; dsimp at e; omega)
  have tail : ∑' j, f j ≤ 0 := by
    rw [← tsum_even_add_odd he ho, ← he.tsum_add ho]
    apply tsum_nonpos
    intro j
    change term n (2*j+2*m+1) + term n (2*j+1+2*m+1) ≤ 0
    rw [show 2*j+1+2*m+1 = (2*j+2*m+1)+1 by omega]
    exact pair_nonpos n _ ⟨j+m, by omega⟩ (by omega)
  have partialNeg : (∑ j ∈ Finset.range (2*m), term n (j+1)) < 0 := by
    have e := (scale_prefix n (2*m)).trans_lt (show (numerator n (2*m) : ℝ) < 0 by exact_mod_cast hnum)
    by_contra! hz
    exact (not_lt_of_ge (mul_nonneg hz (by positivity))) e
  have eq := hs.sum_add_tsum_nat_add (2*m)
  change (∑ j ∈ Finset.range (2*m), term n (j+1)) + ∑' j, f j = polylog n at eq
  linarith

set_option maxRecDepth 20000 in
private lemma negative578 : polylog 578 < 0 :=
  negative_of_prefix 578 912 (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
private lemma negative606 : polylog 606 < 0 :=
  negative_of_prefix 606 912 (by decide) (by decide +kernel)

/-- Weight the values of an integer function by the geometric series at -1/3. -/
private noncomputable def weighted (f : ℤ → ℤ) (k : ℕ) : ℝ :=
  (f k : ℝ)*(-1/3 : ℝ)^k

private lemma difference_sum (f : ℤ → ℤ) (hs : Summable (weighted f)) :
    Summable (weighted (fwdDiff 1 f)) ∧
    (∑' k, weighted (fwdDiff 1 f) k) = 3*(f 0 : ℝ) - 4*(∑' k, weighted f k) := by
  have ht := (summable_nat_add_iff (f := weighted f) 1).mpr hs
  have hd (k : ℕ) : weighted (fwdDiff 1 f) k = (-3)*weighted f (k+1) - weighted f k := by
    simp only [weighted, fwdDiff, Int.cast_sub, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hc := ht.mul_left (-3 : ℝ)
  constructor
  · change Summable (fun k => weighted (fwdDiff 1 f) k)
    simp_rw [hd]
    exact hc.sub hs
  · simp_rw [hd]
    rw [hc.tsum_sub hs, tsum_mul_left]
    have split := hs.sum_add_tsum_nat_add 1
    have hz : weighted f 0 = (f 0 : ℝ) := by simp [weighted]
    rw [Finset.sum_range_one, hz] at split
    linarith

/-- The normalized weighted sum of an integer polynomial of degree at most d
is an integer whose residue modulo 3 is its value at -1. -/
private lemma normalized_sum (d : ℕ) (f : ℤ → ℤ) (hs : Summable (weighted f))
    (hdeg : (fwdDiff (1 : ℤ))^[d+1] f = 0) :
    ∃ z : ℤ, (4 : ℝ)^(d+1) * (∑' k, weighted f k) = 3*z ∧
      (z : ZMod 3) = (f (-1) : ZMod 3) := by
  induction d generalizing f with
  | zero =>
    have hd : fwdDiff (1 : ℤ) f = 0 := by simpa using hdeg
    have hdiff := (difference_sum f hs).2
    have zsum : (∑' k, weighted (0 : ℤ → ℤ) k) = 0 := by simp [weighted]
    rw [hd, zsum] at hdiff
    have hconst : f 0 = f (-1) := by
      have e := congrFun hd (-1)
      simpa [fwdDiff, sub_eq_zero] using e
    exact ⟨f 0, by norm_num; linarith, by rw [hconst]⟩
  | succ d ih =>
    obtain ⟨hsd, he⟩ := difference_sum f hs
    have hdeg' : (fwdDiff (1 : ℤ))^[d+1] (fwdDiff 1 f) = 0 := by
      simpa only [Function.iterate_succ_apply] using hdeg
    obtain ⟨b, hb, hmod⟩ := ih (fwdDiff 1 f) hsd hdeg'
    refine ⟨4^(d+1)*f 0 - b, ?_, ?_⟩
    · push_cast
      rw [pow_succ (4 : ℝ) (d+1)]
      linear_combination (4 : ℝ)^(d+1)*he - hb
    · push_cast
      rw [show (4 : ZMod 3) = 1 by decide, one_pow, one_mul, hmod]
      simp [fwdDiff]

/-- Normalizing the polylogarithm gives an integer congruent to (-1)^n modulo 3. -/
theorem normalized_polylog (n : ℕ) (hn : 0 < n) :
    ∃ z : ℤ, (4 : ℝ)^(n+1) * polylog n = 3*z ∧ (z : ZMod 3) = (-1)^n := by
  let f (x : ℤ) := x^n
  have hs : Summable (weighted f) := by
    change Summable (fun k => weighted f k)
    simpa [weighted, f] using
      (summable_pow_mul_geometric_of_norm_lt_one n (r := (-1/3 : ℝ)) (by norm_num [Real.norm_eq_abs]))
  obtain ⟨z, hz, hmod⟩ := normalized_sum n f hs
    (fwdDiff_iter_pow_eq_zero_of_lt (Nat.lt_succ_self n))
  have hmoment : (∑' k, weighted f k) = polylog n := by
    have split := hs.sum_add_tsum_nat_add 1
    simpa [weighted, f, term, polylog, Nat.ne_of_gt hn] using split.symm
  rw [hmoment] at hz
  exact ⟨z, hz, by simpa [f] using hmod⟩

/-- The polylogarithm that defines A210247 never vanishes at positive indices. -/
theorem polylog_ne_zero (n : ℕ) (hn : 0 < n) : polylog n ≠ 0 := by
  obtain ⟨z, hz, hmod⟩ := normalized_polylog n hn
  have hnz : (z : ZMod 3) ≠ 0 := by rw [hmod]; simp
  intro h
  rw [h, mul_zero] at hz
  have zz : z = 0 := by exact_mod_cast (show (z : ℝ) = 0 by linarith)
  exact hnz (by simp [zz])

end OMA.PolylogSigns

open OMA.PolylogSigns

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210247.main) := by
  intro h
  have eq : a 606 = -a 578 := h 578
  norm_num [a, negative578, negative606] at eq
