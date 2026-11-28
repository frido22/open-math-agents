import OMAStatements.S_oeis_a279557
import Mathlib

namespace OMA.InversionAvoidance
open OMA.S_oeis_a279557

lemma positive_mono {n : ℕ} {e : InversionSeq n} (avoid : Avoids e) {i j : Fin n}
    (hij : i < j) (hj : 0 < (e j).val) : (e i).val ≤ (e j).val := by
  by_contra! h
  let z : Fin n := ⟨0, (Nat.zero_le _).trans_lt i.isLt⟩
  have ez : (e z).val = 0 := by
    have hlt := (e z).isLt
    change (e z).val < 0+1 at hlt
    omega
  have zi : z < i := by
    by_contra! hz
    have eq : i = z := Fin.ext (Nat.le_zero.mp (show i.val ≤ 0 from hz))
    rw [eq, ez] at h
    omega
  have eq := avoid z i j zi hij (by omega) h
  omega

/-- Positive entries are ordered. Once two have appeared, a zero cannot follow. -/
lemma characterize {n : ℕ} {e : InversionSeq n} : Avoids e ↔
    (∀ i j : Fin n, i < j → 0 < (e j).val → (e i).val ≤ (e j).val) ∧
    (∀ i j k : Fin n, i < j → j < k → 0 < (e i).val → 0 < (e j).val → 0 < (e k).val) := by
  constructor
  · intro h
    refine ⟨fun _ _ ij hj => positive_mono h ij hj, ?_⟩
    intro i j k ij jk ei ej
    by_contra! hz
    have := h i j k ij jk (positive_mono h ij ej) (by omega)
    omega
  · rintro ⟨order, zeros⟩ i j k ij jk le lt
    by_cases pos : 0 < (e k).val
    · have := order j k jk pos
      omega
    · by_contra! unequal
      have := zeros i j k ij jk (by omega) (by omega)
      omega

open Finset

/-- Number of positive suffixes, with h units of slack before the first position. -/
def ballot : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m+1, h => ∑ j ∈ range (h+1), ballot m (j+1)

lemma ballot_step (m h : ℕ) :
    ballot (m+1) (h+1) = ballot (m+1) h + ballot m (h+2) := by
  simp only [ballot, sum_range_succ]

/-- A reflection-principle formula in additive form. -/
lemma ballot_formula (m h : ℕ) :
    ballot (m+1) h + (2*m+h+2).choose m = (2*m+h+2).choose (m+1) := by
  induction m generalizing h with
  | zero => simp [ballot, Nat.choose_one_right]
  | succ m ih =>
    induction h with
    | zero =>
      have b := ih 1
      have edge : ballot (m+2) 0 = ballot (m+1) 1 := by simp [ballot]
      rw [edge]
      have sym : (2*m+3).choose (m+2) = (2*m+3).choose (m+1) := by
        simpa only [show 2*m+3-(m+2) = m+1 by omega] using (Nat.choose_symm (n := 2*m+3)
          (k := m+2) (by omega)).symm
      rw [show 2*(m+1)+0+2 = (2*m+3)+1 by omega, Nat.choose_succ_succ',
        Nat.choose_succ_succ' (2*m+3) (m+1), sym]
      simp only [show 2*m+1+2 = 2*m+3 by omega] at b
      omega
    | succ h hi =>
      have b := ih (h+2)
      rw [ballot_step]
      have e : 2*(m+1)+(h+1)+2 = (2*(m+1)+h+2)+1 := by omega
      rw [e, Nat.choose_succ_succ', Nat.choose_succ_succ' (2*(m+1)+h+2) (m+1)]
      rw [show 2*m+(h+2)+2 = 2*(m+1)+h+2 by omega] at b
      omega

lemma ballot_catalan (m : ℕ) : ballot m 1 = catalan (m+1) := by
  have edge : ballot (m+1) 0 = ballot m 1 := by simp [ballot]
  have f := ballot_formula m 0
  rw [edge, show 2*m+0+2 = 2*(m+1) by omega] at f
  have c := succ_mul_catalan_eq_centralBinom (m+1)
  rw [Nat.centralBinom] at c
  have rel := Nat.choose_succ_right_eq (2*(m+1)) m
  rw [show 2*(m+1) - m = m+2 by omega] at rel
  have eq : (m+2) * ballot m 1 = (m+2)*catalan (m+1) := by
    nlinarith [congrArg (fun x : ℕ => (m+2)*x) f]
  exact Nat.eq_of_mul_eq_mul_left (by omega) eq

/-- Number of admissible suffixes of a prefix consisting entirely of zeros. -/
def vacant : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m+1, k => vacant m (k+1) + ∑ j ∈ range k, ballot m (j+2)

lemma vacant_formula (m k : ℕ) :
    vacant m k + ∑ i ∈ range m, ballot i 1 = ballot m (k+1) := by
  induction m generalizing k with
  | zero => simp [vacant, ballot]
  | succ m ih =>
    have smaller := ih (k+1)
    change vacant m (k+1) + _ = ballot m (k+2) at smaller
    have st := ballot_step m k
    have sum : ballot (m+1) k = (∑ j ∈ range k, ballot m (j+2)) + ballot m 1 := by
      rw [ballot, sum_range_succ']
    rw [vacant, sum_range_succ]
    omega

def grow {k : ℕ} (e : InversionSeq k) (x : Fin (k+1)) : InversionSeq (k+1) :=
  Fin.snoc (α := fun i : Fin (k+1) => Fin (i.val+1)) e x

def hits {k : ℕ} (e : InversionSeq k) : ℕ :=
  (univ.filter fun i => 0 < (e i).val).card

def peak {k : ℕ} (e : InversionSeq k) : ℕ :=
  univ.sup fun i => (e i).val

lemma peak_le {k a : ℕ} {e : InversionSeq k} : peak e ≤ a ↔ ∀ i, (e i).val ≤ a := by
  simp [peak, Finset.sup_le_iff]

lemma peak_bound {k : ℕ} (e : InversionSeq k) : peak e ≤ k := by
  apply peak_le.mpr
  intro i
  have := (e i).isLt
  have := i.isLt
  omega

lemma no_hits {k : ℕ} {e : InversionSeq k} : hits e = 0 ↔ ∀ i, (e i).val = 0 := by
  simp [hits, Finset.filter_eq_empty_iff]

lemma no_pair {k : ℕ} {e : InversionSeq k} :
    hits e ≤ 1 ↔ ∀ i j : Fin k, i < j → 0 < (e i).val → 0 < (e j).val → False := by
  simp only [hits, card_le_one, mem_filter, mem_univ, true_and]
  constructor
  · intro h i j ij a b
    exact ij.ne (h i a j b)
  · intro h i a j b
    rcases lt_trichotomy i j with ij | ij | ij
    · exact (h i j ij a b).elim
    · exact ij
    · exact (h j i ij b a).elim

lemma has_peak {k : ℕ} {e : InversionSeq k} : peak e = 0 ↔ hits e = 0 := by
  rw [← Nat.le_zero, peak_le, no_hits]
  simp

lemma peak_grow {k : ℕ} (e : InversionSeq k) (x : Fin (k+1)) :
    peak (grow e x) = max (peak e) x.val := by
  apply le_antisymm
  · apply peak_le.mpr
    simp [grow, Fin.forall_fin_succ']
    exact fun i => Or.inl (peak_le.mp (le_refl (peak e)) i)
  · have h := peak_le.mp (le_refl (peak (grow e x)))
    apply max_le
    · exact peak_le.mpr (fun i => by simpa [grow] using h i.castSucc)
    · simpa [grow] using h (Fin.last k)

lemma hits_grow {k : ℕ} (e : InversionSeq k) (x : Fin (k+1)) :
    hits (grow e x) = hits e + (if x.val = 0 then 0 else 1) := by
  simp only [hits, card_filter]
  rw [Fin.sum_univ_castSucc]
  simp [grow, Nat.pos_iff_ne_zero]

lemma good_grow {k : ℕ} (e : InversionSeq k) (x : Fin (k+1)) :
    Avoids (grow e x) ↔ Avoids e ∧ (if x.val=0 then hits e ≤ 1 else peak e ≤ x.val) := by
  constructor
  · intro h
    have old : Avoids e := fun i j l ij jl le lt => by
      simpa only [grow, Fin.snoc_castSucc] using h i.castSucc j.castSucc l.castSucc
        (by simpa using ij) (by simpa using jl) (by simpa [grow] using le) (by simpa [grow] using lt)
    refine ⟨old, ?_⟩
    split_ifs with hx
    · apply no_pair.mpr
      intro i j ij hi hj
      have hpos := positive_mono old ij hj
      have eq := h i.castSucc j.castSucc (Fin.last k) (by simpa using ij) (Fin.castSucc_lt_last j)
        (by simpa [grow] using hpos) (by simpa [grow, hx] using hj)
      have zero : (e i).val = 0 := by
        simpa only [grow, Fin.snoc_castSucc, Fin.snoc_last, hx] using eq
      exact (Nat.ne_of_gt hi) zero
    · apply peak_le.mpr
      intro i
      have e := positive_mono h (Fin.castSucc_lt_last i)
        (by simpa [grow] using (Nat.pos_of_ne_zero hx))
      simpa [grow] using e
  · rintro ⟨old, allowed⟩ i j l ij jl le lt
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    swap
    · exact ((not_lt_of_ge (Fin.le_last _)) ij).elim
    obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
    swap
    · exact ((not_lt_of_ge (Fin.le_last _)) jl).elim
    have ij' : i < j := by simpa using ij
    obtain ⟨l, rfl⟩ | rfl := l.eq_castSucc_or_eq_last
    · simpa [grow] using old i j l ij' (by simpa using jl)
        (by simpa [grow] using le) (by simpa [grow] using lt)
    · simp only [grow, Fin.snoc_castSucc, Fin.snoc_last] at le lt ⊢
      split_ifs at allowed with hx
      · by_contra! hne
        exact no_pair.mp allowed i j ij' (by omega) (by omega)
      · exact (not_lt_of_ge (peak_le.mp allowed j) lt).elim

lemma reflected (k t : ℕ) (ht : t ≤ k) (f : ℕ → ℕ) :
    (∑ i : Fin k, if t ≤ i.val then f (k-1-i.val) else 0) = ∑ j ∈ range (k-t), f j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if t ≤ i then f (k-1-i) else 0)]
  rw [← sum_range_reflect (fun i => if t ≤ i then f (k-1-i) else 0) k]
  calc
    _ = ∑ j ∈ range k, if j < k-t then f j else 0 := by
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [show k-1-(k-1-j) = j by omega]
      split_ifs <;> omega
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext j
      simp
      omega

/-- A prefix with just one positive entry has one extra choice: it may still
append a zero. The ballot recurrence incorporates that choice as one extra unit
of slack. After two positive entries, only the ordinary slack remains. -/
def weight (m k c p : ℕ) : ℕ :=
  if c=0 then vacant m k else if c=1 then ballot m (k-p+1) else ballot m (k-p)

lemma next_weight (m k c p : ℕ) (hp : p ≤ k) (empty : p = 0 ↔ c = 0) :
    (if c ≤ 1 then weight m (k+1) c p else 0) +
    (∑ j : Fin k, if p ≤ j.val+1 then weight m (k+1) (c+1) (j.val+1) else 0) =
      weight (m+1) k c p := by
  by_cases hc : c = 0
  · have pz := empty.mpr hc
    subst c
    subst p
    simp only [weight, if_true, Nat.zero_le, zero_add, one_ne_zero, if_false,
      Nat.add_sub_add_right, vacant]
    congr 1
    have e := reflected k 0 (Nat.zero_le _) (fun j => ballot m (j+2))
    simp only [Nat.zero_le, if_true, Nat.sub_zero] at e
    rw [← e]
    apply Fintype.sum_congr
    intro j
    congr 1
    have := j.isLt
    omega
  · have pp : 0 < p := by have := empty.mp; omega
    have sum : (∑ j : Fin k, if p ≤ j.val+1 then weight m (k+1) (c+1) (j.val+1) else 0) =
        ballot (m+1) (k-p) := by
      have e := reflected k (p-1) (by omega) (fun j => ballot m (j+1))
      rw [show k-(p-1) = k-p+1 by omega] at e
      rw [ballot, ← e]
      apply Fintype.sum_congr
      intro j
      by_cases hj : p ≤ j.val+1
      · have hj' : p-1 ≤ j.val := by omega
        simp only [hj, hj', if_true, weight, show c+1 ≠ 0 by omega, show c+1 ≠ 1 by omega,
          if_false]
        congr 1
        have := j.isLt
        omega
      · simp [hj, show ¬ p-1 ≤ j.val by omega]
    rw [sum]
    by_cases one : c = 1
    · subst c
      simp only [weight, one_ne_zero, if_false, if_true, le_refl]
      rw [ballot_step m (k-p), show k+1-p+1 = k-p+2 by omega]
      omega
    · simp [weight, hc, one, show ¬ c ≤ 1 by omega]

open Classical in
noncomputable def ways : (m k : ℕ) → InversionSeq k → ℕ
  | 0, _, e => if Avoids e then 1 else 0
  | m+1, k, e => ∑ x : Fin (k+1), ways m (k+1) (grow e x)

open Classical in
lemma ways_formula (m k : ℕ) (e : InversionSeq k) :
    ways m k e = if Avoids e then weight m k (hits e) (peak e) else 0 := by
  induction m generalizing k with
  | zero => simp [ways, weight, vacant, ballot]
  | succ m ih =>
    rw [ways, Fin.sum_univ_succ]
    simp_rw [ih, good_grow, hits_grow, peak_grow]
    by_cases he : Avoids e
    · rw [if_pos he, ← next_weight m k (hits e) (peak e) (peak_bound e) has_peak]
      simp only [he, true_and, Fin.val_zero, Fin.val_succ, if_true, add_zero, _root_.max_zero,
        Nat.succ_ne_zero, if_false]
      apply congrArg (fun v => (if hits e ≤ 1 then weight m (k+1) (hits e) (peak e) else 0) + v)
      apply Fintype.sum_congr
      intro j
      split_ifs with h
      · rw [max_eq_right h]
      · rfl
    · simp [he]

lemma total (m k : ℕ) : (∑ e : InversionSeq k, ways m k e) = count (k+m) := by
  classical
  induction m generalizing k with
  | zero => simp only [ways, Nat.add_zero, count, card_filter]
  | succ m ih =>
    change (∑ e : InversionSeq k, ∑ x : Fin (k+1), ways m (k+1) (grow e x)) = _
    rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun pair : Fin (k+1) × InversionSeq k =>
      ways m (k+1) (grow pair.2 pair.1))]
    calc
      _ = ∑ e : InversionSeq (k+1), ways m (k+1) e :=
        (Fin.snocEquiv (fun i : Fin (k+1) => Fin (i.val+1))).sum_comp (ways m (k+1))
      _ = _ := by rw [ih, show k+1+m = k+(m+1) by omega]

lemma count_eq_vacant (n : ℕ) : count n = vacant n 0 := by
  classical
  let e₀ : InversionSeq 0 := fun i => Fin.elim0 i
  have hu : (univ : Finset (InversionSeq 0)) = {e₀} := by
    ext e
    simp only [mem_univ, mem_singleton, true_iff]
    exact funext (fun i => Fin.elim0 i)
  have h : Avoids e₀ := fun i => Fin.elim0 i
  have eq := total n 0
  rw [hu, sum_singleton, ways_formula, if_pos h, Nat.zero_add] at eq
  simpa [weight, hits] using eq.symm

end OMA.InversionAvoidance

open OMA.InversionAvoidance OMA.S_oeis_a279557 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a279557.main := by
  intro n
  rw [count_eq_vacant]
  have e := vacant_formula n 0
  simp only [ballot_catalan, zero_add] at e
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simpa [Nat.add_comm] using e
