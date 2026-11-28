import OMAStatements.S_oeis_a271356
import Mathlib

open OMA.S_oeis_a271356

namespace OMA.FibonacciProducts

abbrev F (n : ℕ) : ℤ := Nat.fib n

lemma fstep (n : ℕ) : F (n + 2) = F n + F (n + 1) := by
  exact_mod_cast (@Nat.fib_add_two n)

lemma determinant (i g : ℕ) :
    F (i + 1) * F (i + g) - F i * F (i + g + 1) = (-1 : ℤ)^i * F g := by
  induction i with
  | zero => simp [F]
  | succ i ih =>
    change F (i + 2) * F (i + 1 + g) - F (i + 1) * F (i + 1 + g + 1) =
      (-1 : ℤ)^(i + 1) * F g
    rw [show i + 1 + g = i + g + 1 by omega, fstep i, fstep (i + g), pow_succ]
    linear_combination -ih

/-- Vajda's identity controls the ordering at each fixed sum of indices. -/
lemma vajda (i g : ℕ) : ∀ h : ℕ,
    F (i + h) * F (i + g) - F i * F (i + h + g) = (-1 : ℤ)^i * F h * F g
  | 0 => by simp [F]
  | 1 => by
    rw [show i + 1 + g = i + g + 1 by omega, determinant]
    simp [F]
  | h + 2 => by
    have h0 := vajda i g h
    have h1 := vajda i g (h + 1)
    rw [show i + (h + 1) = i + h + 1 by omega,
      show i + h + 1 + g = i + h + g + 1 by omega] at h1
    rw [show i + (h + 2) = i + h + 2 by omega,
      show i + h + 2 + g = i + h + g + 2 by omega, fstep (i + h),
      fstep (i + h + g), fstep h]
    linear_combination h0 + h1

def val (s i : ℕ) : ℕ := Nat.fib i * Nat.fib (s - i)
def valid (s i : ℕ) : Prop := 3 ≤ i ∧ i < s - i

lemma allowed {s i : ℕ} (hi : valid s i) : IsProduct (val s i) :=
  ⟨i, s - i, hi.1, hi.2, rfl⟩

lemma difference {s i k : ℕ} (hl : i < k) (hk : valid s k) :
    (val s k : ℤ) - val s i = (-1 : ℤ)^i * F (k - i) * F (s - i - k) := by
  obtain ⟨_, h⟩ := hk
  have e := vajda i (s - i - k) (k - i)
  rw [show i + (k - i) = k by omega, show i + (s - i - k) = s - k by omega,
    show k + (s - i - k) = s - i by omega] at e
  simpa [val, F] using e

lemma gap_even {s i k : ℕ} (hl : i < k) (hk : valid s k) (he : i % 2 = 0) :
    val s k = val s i + Nat.fib (k - i) * Nat.fib (s - i - k) := by
  have e := difference hl hk
  rw [neg_one_pow_eq_ite, if_pos (Nat.even_iff.mpr he), one_mul] at e
  exact_mod_cast (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)

lemma gap_odd {s i k : ℕ} (hl : i < k) (hk : valid s k) (he : i % 2 = 1) :
    val s i = val s k + Nat.fib (k - i) * Nat.fib (s - i - k) := by
  have e := difference hl hk
  rw [neg_one_pow_eq_ite, if_neg (by simpa [Nat.even_iff] using (show i % 2 ≠ 0 by omega)),
    neg_one_mul, neg_mul] at e
  have eq : (val s i : ℤ) = val s k + F (k - i) * F (s - i - k) := by omega
  exact_mod_cast eq

lemma gap_pos {s i k : ℕ} (hl : i < k) (hk : valid s k) :
    0 < Nat.fib (k - i) * Nat.fib (s - i - k) := by
  have h := hk.2
  exact Nat.mul_pos (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega))

lemma even_lt {s i k : ℕ} (hl : i < k) (hk : valid s k) (he : i % 2 = 0) :
    val s i < val s k := by
  have e := gap_even hl hk he
  have h := gap_pos hl hk
  omega

lemma odd_gt {s i k : ℕ} (hl : i < k) (hk : valid s k) (he : i % 2 = 1) :
    val s k < val s i := by
  have e := gap_odd hl hk he
  have h := gap_pos hl hk
  omega

lemma short_step {i j : ℕ} (h₁ : i < j) (h₂ : j ≤ i + 2) :
    Nat.fib (j - i) = 1 := by
  rcases (show j - i = 1 ∨ j - i = 2 by omega) with h | h <;> rw [h] <;> decide

lemma same_layer {s i j : ℕ} (hi : valid s i) (hj : valid s j)
    (lt : val s i < val s j)
    (adj : ∀ z, val s i < z → z < val s j → ¬ IsProduct z) :
    ∃ k, val s j - val s i = Nat.fib k := by
  obtain ⟨ii, is⟩ := hi
  obtain ⟨ji, js⟩ := hj
  rcases lt_trichotomy i j with h | h | h
  · have parity : i % 2 = 0 := by
      by_contra! hn
      have := odd_gt h ⟨ji, js⟩ (by omega)
      omega
    have close : j ≤ i + 2 := by
      by_contra! far
      have hm : valid s (i + 2) := ⟨by omega, by omega⟩
      exact adj _ (even_lt (by omega : i < i + 2) hm parity)
        (even_lt far ⟨ji, js⟩ (by omega)) (allowed hm)
    have e := gap_even h ⟨ji, js⟩ parity
    rw [short_step h close, one_mul] at e
    exact ⟨s - i - j, by omega⟩
  · subst j
    omega
  · have parity : j % 2 = 1 := by
      by_contra! hn
      have := even_lt h ⟨ii, is⟩ (by omega)
      omega
    have close : i ≤ j + 2 := by
      by_contra! far
      have hm : valid s (j + 2) := ⟨by omega, by omega⟩
      exact adj _ (odd_gt far ⟨ii, is⟩ (by omega))
        (odd_gt (by omega : j < j + 2) hm parity) (allowed hm)
    have e := gap_odd h ⟨ii, is⟩ parity
    rw [short_step h close, one_mul] at e
    exact ⟨s - j - i, by omega⟩

lemma product_bounds {i j : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j) :
    Nat.fib (i + j - 2) < Nat.fib i * Nat.fib j ∧
    Nat.fib i * Nat.fib j < Nat.fib (i + j - 1) := by
  have low := Nat.fib_add (i - 2) (j - 1)
  have high := Nat.fib_add (i - 1) (j - 1)
  rw [show i - 2 + (j - 1) + 1 = i + j - 2 by omega,
    show i - 2 + 1 = i - 1 by omega, show j - 1 + 1 = j by omega] at low
  rw [show i - 1 + (j - 1) + 1 = i + j - 1 by omega,
    show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega] at high
  have fib_i := @Nat.fib_add_two (i - 2)
  have fib_j := @Nat.fib_add_two (j - 2)
  rw [show i - 2 + 2 = i by omega, show i - 2 + 1 = i - 1 by omega] at fib_i
  rw [show j - 2 + 2 = j by omega, show j - 2 + 1 = j - 1 by omega] at fib_j
  constructor
  · have pos := Nat.mul_pos (Nat.fib_pos.mpr (by omega : 0 < i - 2))
      (Nat.fib_pos.mpr (by omega : 0 < j - 2))
    nlinarith only [low, congrArg (· * Nat.fib j) fib_i, congrArg (Nat.fib (i-2) * ·) fib_j, pos]
  · have pos := Nat.mul_pos (Nat.fib_pos.mpr (by omega : 0 < i - 1))
      (Nat.fib_pos.mpr (by omega : 0 < j - 1))
    omega

lemma strips {s i : ℕ} (hi : valid s i) :
    Nat.fib (s - 2) < val s i ∧ val s i < Nat.fib (s - 1) := by
  obtain ⟨h₁, h₂⟩ := hi
  have e := product_bounds h₁ (by omega : 3 ≤ s - i)
  simpa only [show i + (s - i) = s by omega, val] using e

lemma layer_lt {s t i j : ℕ} (hs : valid s i) (ht : valid t j) (h : s < t) :
    val s i < val t j :=
  lt_trans (lt_of_lt_of_le (strips hs).2 (Nat.fib_mono (by omega : s - 1 ≤ t - 2)))
    (strips ht).1

lemma layer_max {s i : ℕ} (hi : valid s i) : val s i ≤ val s 3 := by
  rcases hi.1.eq_or_lt with he | hl
  · rw [he]
  · exact (odd_gt hl hi (by decide)).le

lemma layer_min {s i : ℕ} (hi : valid s i) (hs : 9 ≤ s) : val s 4 ≤ val s i := by
  have h₃ := hi.1
  rcases lt_trichotomy i 4 with hl | he | hg
  · have eq : i = 3 := by omega
    rw [eq]
    exact (odd_gt (by decide : 3 < 4) (⟨by decide, by omega⟩ : valid s 4) (by decide)).le
  · rw [he]
  · exact (even_lt hg hi (by decide)).le

lemma repr {x : ℕ} (hx : IsProduct x) : ∃ s i, valid s i ∧ x = val s i := by
  obtain ⟨i, j, hi, hj, rfl⟩ := hx
  exact ⟨i + j, i, by simpa [valid] using And.intro hi hj, by simp [val]⟩

end OMA.FibonacciProducts

open OMA.FibonacciProducts

theorem OMA.solution : type_of% @OMA.S_oeis_a271356.main := by
  intro x y hx hy lt early adj
  obtain ⟨s, i, hi, rfl⟩ := repr hx
  obtain ⟨t, j, hj, rfl⟩ := repr hy
  rcases lt_trichotomy s t with h | h | h
  · have h₁ := hi.1
    have h₂ := hi.2
    have middle : valid (s + 1) 3 := ⟨by decide, by omega⟩
    have ht : t = s + 1 := by
      by_contra! hn
      exact adj _ (layer_lt hi middle (by omega)) (layer_lt middle hj (by omega)) (allowed middle)
    subst t
    have hs : 8 ≤ s := by
      by_contra! hn
      obtain ⟨u, hu, ul⟩ := early
      obtain ⟨r, k, hk, rfl⟩ := repr hu
      have h₃ := hk.1
      have h₄ := hk.2
      have seven : s = 7 := by omega
      have three : i = 3 := by omega
      by_cases larger : s < r
      · exact (not_lt_of_gt (layer_lt hi hk larger)) ul
      · have rr : r = s := by omega
        have kk : k = i := by omega
        subst r
        subst k
        exact (lt_irrefl _) ul
    have vmax : valid s 3 := ⟨by decide, by omega⟩
    have vmin : valid (s + 1) 4 := ⟨by decide, by omega⟩
    have ex : val s i = val s 3 := by
      by_contra! hn
      exact adj _ (lt_of_le_of_ne (layer_max hi) hn)
        (layer_lt vmax hj (by omega)) (allowed vmax)
    have ey : val (s + 1) j = val (s + 1) 4 := by
      by_contra! hn
      exact adj _ (layer_lt hi vmin (by omega))
        (lt_of_le_of_ne (layer_min hj (by omega)) (Ne.symm hn)) (allowed vmin)
    rw [ex, ey]
    refine ⟨s - 3, ?_⟩
    simp only [val, show s + 1 - 4 = s - 3 by omega, show Nat.fib 4 = 3 by decide,
      show Nat.fib 3 = 2 by decide]
    omega
  · subst t
    exact same_layer hi hj lt adj
  · exact False.elim ((not_lt_of_gt (layer_lt hj hi h)) lt)
