import OMAStatements.S_oeis_a100833
import Mathlib

/-!
Layman's greedy word consists of blocks `1, 2, 3 + v₂(q)`. Equal letters enclose
some larger letter, so a square would repeat its largest letter. Lowering a ruler
letter to `3 + j` creates a square with half - length `3 * 2 ^ j`.
-/

namespace OMA.LaymanWord

open OMA.S_oeis_a100833 Finset

private abbrev val (q : ℕ) := padicValNat 2 q

private lemma pow_dvd {q j : ℕ} (hq : 0 < q) : 2 ^ j ∣ q ↔ j ≤ val q :=
  padicValNat_dvd_iff_le hq.ne'

private lemma odd_factor {q : ℕ} (hq : 0 < q) : ∃ k, q = 2 ^ val q * (2 * k + 1) := by
  obtain ⟨r, hr⟩ := (pow_dvd hq).2 (le_refl (val q))
  have odd : ¬ 2 ∣ r := by
    rintro ⟨b, hb⟩
    apply pow_succ_padicValNat_not_dvd (p := 2) hq.ne'
    exact ⟨b, by calc
      q = 2 ^ val q * (2 * b) := hr.trans (by rw [hb])
      _ = 2 ^ (val q + 1) * b := by rw [pow_succ, mul_assoc]⟩
  refine ⟨r / 2, hr.trans ?_⟩
  congr 1
  omega

private lemma larger_valuation_between {q r : ℕ} (hq : 0 < q) (hqr : q < r) (eq : val q = val r) :
    ∃ t, q < t ∧ t < r ∧ val q < val t := by
  obtain ⟨a, ha⟩ := odd_factor hq
  obtain ⟨b, hb⟩ := odd_factor (hq.trans hqr)
  rw [← eq] at hb
  let u := 2 ^ val q
  have hu : 0 < u := pow_pos (by decide) _
  have ha' : q = u * (2 * a + 1) := ha
  have hb' : r = u * (2 * b + 1) := hb
  have ab : 2 * a + 1 < 2 * b + 1 := (Nat.mul_lt_mul_left hu).mp (ha' ▸ hb' ▸ hqr)
  let t := u * (2 * a + 2)
  have qt : q < t := by rw [ha']; exact (Nat.mul_lt_mul_left hu).mpr (by omega)
  refine ⟨t, qt, ?_, ?_⟩
  · rw [hb']; exact (Nat.mul_lt_mul_left hu).mpr (by omega)
  · apply (pow_dvd (hq.trans qt)).mp
    exact ⟨a + 1, by dsimp [t,u]; rw [pow_succ]; ring⟩

private def word (n : ℕ) : ℕ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then 2 else 3 + val (n / 3)

private lemma word_pos (n : ℕ) : 0 < word n := by unfold word; split_ifs <;> omega

private lemma same_class {x y : ℕ} (e : word x = word y) : x % 3 = y % 3 := by
  unfold word at e
  split_ifs at e <;> omega

private lemma larger_letter_between {x y : ℕ} (hx : 0 < x) (hxy : x < y) (eq : word x = word y) :
    ∃ t, x < t ∧ t < y ∧ word x < word t := by
  have cls := same_class eq
  by_cases h1 : x % 3 = 1
  · refine ⟨x + 1, by omega, by omega, ?_⟩
    simp [word, h1, show (x + 1) % 3 = 2 by omega]
  by_cases h2 : x % 3 = 2
  · refine ⟨x + 1, by omega, by omega, ?_⟩
    simp [word, h2, show (x + 1) % 3 = 0 by omega]
    omega
  have x0 : x % 3 = 0 := by omega
  have y0 : y % 3 = 0 := by omega
  simp [word, x0, y0] at eq
  obtain ⟨t, xt, ty, hval⟩ := larger_valuation_between (q := x / 3) (r := y / 3) (by omega) (by omega) eq
  exact ⟨3 * t, by omega, by omega, by simpa [word, x0] using hval⟩

private lemma word_allowed (n : ℕ) : AllowedEnd word n := by
  constructor
  · intro s hs hsn
    let i := (s + n - 1) / 2
    refine ⟨i, by dsimp [i]; omega, by dsimp [i]; omega, ?_⟩
    intro eq
    have := same_class eq
    dsimp [i] at this
    omega
  · intro d hd bound
    by_contra! square
    let start := n + 1 - 2 * d
    have hs : 0 < start := by dsimp [start]; omega
    have hn : start ≤ n := by dsimp [start]; omega
    obtain ⟨p, hp, maximal⟩ := (Icc start n).exists_max_image word (nonempty_Icc.mpr hn)
    obtain ⟨lo, hi⟩ := mem_Icc.mp hp
    have clash {x y : ℕ} (h1 : start ≤ x) (h2 : x < y) (h3 : y ≤ n)
        (eq : word x = word y) (hm : word x = word p) : False := by
      obtain ⟨t, xt, ty, ht⟩ := larger_letter_between (by omega) h2 eq
      have := maximal t (mem_Icc.mpr ⟨by omega, by omega⟩)
      omega
    by_cases last : n - d < p
    · have h := square p last hi
      exact clash (x := p - d) (y := p) (by dsimp [start] at *; omega) (by omega) hi h.symm h.symm
    · have h := square (p + d) (by dsimp [start] at *; omega) (by omega)
      rw [Nat.add_sub_cancel] at h
      exact clash lo (by omega : p < p + d) (by omega) h.symm rfl

private def candidate (n c i : ℕ) : ℕ := if i < n ∧ 0 < i then word i else c

private lemma before {n c i : ℕ} (hi : 0 < i) (hin : i < n) : candidate n c i = word i :=
  if_pos ⟨hin, hi⟩

@[simp] private lemma at_end (n c : ℕ) : candidate n c n = c := by simp [candidate]

private lemma candidate_allowed (n : ℕ) : AllowedEnd (candidate n (word n)) n := by
  have same {i : ℕ} (hi : 0 < i) (hin : i ≤ n) : candidate n (word n) i = word i := by
    rcases hin.eq_or_lt with rfl | h
    · exact at_end ..
    · exact before hi h
  obtain ⟨pal, sq⟩ := word_allowed n
  constructor
  · intro s hs hsn
    obtain ⟨i, si, hin, mismatch⟩ := pal s hs hsn
    exact ⟨i, si, hin, by rwa [same (by omega) hin, same (by omega) (by omega)]⟩
  · intro d hd bound
    obtain ⟨i, lo, hi, mismatch⟩ := sq d hd bound
    exact ⟨i, lo, hi, by rwa [same (by omega) hi, same (by omega) (by omega)]⟩

private lemma different_recent {m n c : ℕ} (hm : 0 < m) (gap : n = m + 1 ∨ n = m + 2)
    (allowed : AllowedEnd (candidate n c) n) : c ≠ word m := by
  rintro rfl
  obtain ⟨i, lo, hi, mismatch⟩ := allowed.1 m hm (by omega)
  apply mismatch
  by_cases im : i = m
  · subst i
    rw [show m + n - m = n by omega, at_end, before hm (by omega)]
  by_cases ein : i = n
  · subst i
    rw [show m + n - n = m by omega, at_end, before hm (by omega)]
  rw [show m + n - i = i by omega]

private lemma val_of_odd_multiple (j k : ℕ) : val (2 ^ j * (2 * k + 1)) = j := by
  unfold val
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

private lemma val_of_congr {x y j : ℕ} (hx : 0 < x) (hy : 0 < y) (nd : ¬ 2 ^ j ∣ x)
    (e : Nat.ModEq (2 ^ j) x y) : val x = val y := by
  have lt : val x < j := lt_of_not_ge (fun h => nd ((pow_dvd hx).mpr h))
  have lo := (pow_dvd hy).mp ((e.dvd_iff (pow_dvd_pow 2 lt.le)).mp ((pow_dvd hx).mpr (le_refl (val x))))
  have hi : ¬ val x + 1 ≤ val y := fun h => pow_succ_padicValNat_not_dvd (p := 2) hx.ne'
    ((e.dvd_iff (pow_dvd_pow 2 lt)).mpr ((pow_dvd hy).mpr h))
  omega

/-- The two blocks of ruler values before `q` agree except at the endpoint. -/
private lemma ruler_blocks {q j : ℕ} (hq : 0 < q) (hj : j < val q) :
    2 * 2 ^ j ≤ q ∧ val (q - 2 ^ j) = j ∧
    ∀ x, q - 2 ^ j < x → x < q → val x = val (x - 2 ^ j) := by
  let u := 2 ^ j
  have hu : 0 < u := pow_pos (by decide) _
  have div : 2 * u ∣ q := by simpa [u, pow_succ, Nat.mul_comm] using (pow_dvd hq).mpr hj
  have bound : 2 * u ≤ q := Nat.le_of_dvd hq div
  have uq : u ∣ q := (dvd_mul_left u 2).trans div
  refine ⟨bound, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := div
    cases m with
    | zero => simp_all
    | succ m =>
      have eq : q = u * (2 * m + 1) + u := hm.trans (by ring)
      change val (q - u) = j
      rw [show q - u = u * (2 * m + 1) by omega]
      exact val_of_odd_multiple j m
  · intro x left right
    change q - u < x at left
    have nd : ¬ u ∣ x := by
      intro dvd
      have := Nat.le_of_dvd (by omega : 0 < q - x) (Nat.dvd_sub uq dvd)
      omega
    apply val_of_congr (j := j) (by omega) (by change 0 < x - u; omega) nd
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by change x - u ≤ x; omega)).mpr
    change u ∣ x - (x - u)
    rw [show x - (x - u)=u by omega]

private lemma lowered_square {q j : ℕ} (hq : 0 < q) (hj : j < val q) :
    ¬ AllowedEnd (candidate (3 * q) (3 + j)) (3 * q) := by
  intro allowed
  let u := 2 ^ j
  have hu : 0 < u := pow_pos (by decide) _
  obtain ⟨bound, at_boundary, inside⟩ := ruler_blocks hq hj
  change 2 * u ≤ q at bound
  change val (q - u) = j at at_boundary
  obtain ⟨i, lo, hi, mismatch⟩ := allowed.2 (3 * u) (by omega) (by omega)
  apply mismatch
  by_cases last : i = 3 * q
  · subst i
    rw [at_end, before (by omega) (by omega), show 3 * q - 3 * u = 3 * (q - u) by omega]
    simp [word, at_boundary]
  rw [before (by omega) (by omega), before (by omega) (by omega)]
  by_cases zero : i % 3 = 0
  · let x := i / 3
    have ie : i = 3 * x := by dsimp [x]; omega
    have ie' : i - 3 * u = 3 * (x - u) := by omega
    have vals := inside x (by change q - u < x; omega) (by omega)
    rw [ie', ie]
    simpa [word] using vals
  have mods : (i - 3 * u) % 3 = i % 3 := by omega
  unfold word
  simp only [mods]
  split_ifs <;> omega

private lemma least_allowed {n c : ℕ} (hn : 0 < n) (hc : 0 < c)
    (allowed : AllowedEnd (candidate n c) n) : word n ≤ c := by
  by_cases one : n % 3 = 1
  · simp [word, one]
    omega
  have prev_one (m : ℕ) (hm : 0 < m) (gap : n = m + 1 ∨ n = m + 2) (one : m % 3 = 1) : c ≠ 1 := by
    simpa [word, one] using different_recent hm gap allowed
  by_cases two : n % 3 = 2
  · have := prev_one (n - 1) (by omega) (by omega) (by omega)
    simp [word, two]
    omega
  have residue : n % 3 = 0 := by omega
  have c1 := prev_one (n - 2) (by omega) (by omega) (by omega)
  have c2 : c ≠ 2 := by
    simpa [word, show (n - 1) % 3 = 2 by omega] using
      different_recent (m := n - 1) (by omega) (by omega) allowed
  by_contra! lt
  simp [word, residue] at lt
  let j := c - 3
  have hj : j < val (n / 3) := by dsimp [j]; omega
  have h := lowered_square (by omega : 0 < n / 3) hj
  exact h (by simpa only [show 3 * (n / 3) = n by omega, show 3 + j = c by dsimp [j]; omega] using allowed)

private lemma greedy (n : ℕ) (hn : 0 < n) : a n = word n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [a, if_neg hn.ne']
    let S := {c : ℕ | 0 < c ∧ AllowedEnd (candidate n c) n}
    have sets : {c : ℕ | 0 < c ∧ AllowedEnd (fun i => if _h : i < n ∧ 0 < i then a i else c) n} = S := by
      ext c
      have fs : (fun i => if _h : i < n ∧ 0 < i then a i else c) = candidate n c := by
        funext i
        by_cases hi : i < n ∧ 0 < i
        · simp [candidate, hi, ih i hi.1 hi.2]
        · simp [candidate, hi]
      change (0 < c ∧ AllowedEnd _ n) ↔ (0 < c ∧ AllowedEnd (candidate n c) n)
      rw [fs]
    rw [sets]
    have mem : word n ∈ S := ⟨word_pos n, candidate_allowed n⟩
    have low := Nat.sInf_mem (Set.nonempty_of_mem mem)
    exact (Nat.sInf_le mem).antisymm (least_allowed hn low.1 low.2)

end OMA.LaymanWord

open OMA.S_oeis_a100833 OMA.LaymanWord

theorem OMA.solution : type_of% @OMA.S_oeis_a100833.main := fun n hn => greedy n hn
