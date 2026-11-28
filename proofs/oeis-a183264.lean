import OMAStatements.S_oeis_a183264

namespace OMA.Hardin

open OMA.S_oeis_a183264

variable {α : Type*} [LinearOrder α]

private def build (M : α) (k : ℕ) (s left : Multiset α) : List α :=
  left.sort (· ≤ ·) ++ List.replicate (k + 1) M ++ (s - left).sort (· ≥ ·)

private lemma beforePeak (M : α) (u v : List α) (hu : ∀ x ∈ u, x < M) :
    (u ++ M :: v).takeWhile (fun x => decide (x < M)) = u := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    have hx := hu x (by simp)
    have ht : ∀ y ∈ xs, y < M := fun y hy => hu y (by simp [hy])
    simp [hx, ih ht]

/-- The prefix before the first copy of the maximum recovers the left multiset. -/
private lemma recover (M : α) (k : ℕ) (s l : Multiset α) (hl : ∀ x ∈ l, x < M) :
    (((build M k s l).takeWhile (fun x => decide (x < M)) : List α) : Multiset α) = l := by
  simp only [build, List.append_assoc, List.replicate_succ, List.cons_append]
  rw [beforePeak M _ _ (fun x hx => hl x ((Multiset.mem_sort _).1 hx)), Multiset.sort_eq]

private lemma absent {M : α} {s : Multiset α} (h : ∀ x ∈ s, x < M) : s.count M = 0 :=
  Multiset.count_eq_zero_of_notMem (fun hm => (lt_irrefl M) (h M hm))

/-- There is one word for each choice of a submultiset of the lower letters. -/
private lemma peakCard (M : α) (s : Multiset α) (k : ℕ) (hs : ∀ x ∈ s, x < M) :
    (peakWords M (s + Multiset.replicate (k + 1) M)).ncard = (Finset.Iic s).card := by
  classical
  have lower (l : Multiset α) (hl : l ≤ s) : ∀ x ∈ l, x < M :=
    fun x hx => hs x (Multiset.mem_of_le hl hx)
  have eq : peakWords M (s + Multiset.replicate (k + 1) M) =
      (↑((Finset.Iic s).image (build M k s)) : Set (List α)) := by
    ext w
    simp only [peakWords, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_Iic]
    constructor
    · rintro ⟨content, u, v, j, hu, hv, rfl⟩
      simp only [← Multiset.coe_add, Multiset.sort_eq, Multiset.coe_replicate] at content
      have mult := congrArg (Multiset.count M) content
      simp only [Multiset.count_add, Multiset.count_replicate_self, absent hu, absent hv,
        absent hs, zero_add, add_zero] at mult
      have jk : j = k := by omega
      subst j
      have uv : u + v = s := by
        apply add_right_cancel (b := Multiset.replicate (k + 1) M)
        simpa only [add_right_comm] using content
      subst s
      exact ⟨u, le_self_add, by simp [build]⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, u, s - u, k, lower u hu, lower _ (Multiset.sub_le_self _ _), rfl⟩
      simp only [build, ← Multiset.coe_add, Multiset.sort_eq, Multiset.coe_replicate]
      calc
        _ = (s - u + u) + Multiset.replicate (k + 1) M := by ac_rfl
        _ = _ := by rw [tsub_add_cancel_of_le hu]
  rw [eq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  intro l hl r hr eqw
  have h := congrArg (fun w : List α => ((w.takeWhile (fun x => decide (x < M)) : List α) : Multiset α)) eqw
  exact (recover M k s l (lower l (Finset.mem_Iic.mp hl))).symm.trans
    (h.trans (recover M k s r (lower r (Finset.mem_Iic.mp hr))))

private lemma distinctChoices (s : Finset α) : (Finset.Iic s.val).card = 2 ^ s.card := by
  rw [Multiset.card_Iic, Finset.val_toFinset]
  calc
    _ = ∏ _x ∈ s, 2 := Finset.prod_congr rfl fun x hx => by
      rw [Multiset.count_eq_one_of_mem s.nodup hx]
    _ = _ := by simp

private lemma repeatedChoices (s : Finset α) (r : α) (hr : r ∈ s) :
    (Finset.Iic (r ::ₘ s.val)).card = 3 * 2 ^ (s.card - 1) := by
  rw [Multiset.card_Iic, Multiset.toFinset_cons, Finset.val_toFinset, Finset.insert_eq_of_mem hr,
    ← Finset.mul_prod_erase s _ hr]
  rw [Multiset.count_cons_self, Multiset.count_eq_one_of_mem s.nodup hr]
  congr 1
  calc
    _ = ∏ _x ∈ s.erase r, 2 := Finset.prod_congr rfl fun x hx => by
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
      rw [Multiset.count_cons_of_ne hne, Multiset.count_eq_one_of_mem s.nodup hmem]
    _ = _ := by simp [Finset.card_erase_of_mem hr]

private lemma countAlphabet (s : Finset α) (h : s.Nonempty) :
    countRepeats s = 2 ^ (s.card - 1) + (s.card - 1) * (3 * 2 ^ (s.card - 2)) := by
  let M := s.max' h
  let low := s.erase M
  have hm : M ∈ s := s.max'_mem h
  have hlow : ∀ x ∈ low.val, x < M := fun _ hx => s.lt_max'_of_mem_erase_max' h hx
  have splitBag : M ::ₘ low.val = s.val := Multiset.cons_erase hm
  have restore : low.val + {M} = s.val := by
    rw [add_comm, Multiset.singleton_add, splitBag]
  have hcard : low.card = s.card - 1 := Finset.card_erase_of_mem hm
  have top : (peakWords M (M ::ₘ s.val)).ncard = 2 ^ low.card := by
    rw [← distinctChoices]
    convert peakCard M low.val 1 hlow using 2
    simp [Multiset.replicate_succ, restore]
  have lower (r : α) (hr : r ∈ low) :
      (peakWords M (r ::ₘ s.val)).ncard = 3 * 2 ^ (low.card - 1) := by
    rw [← repeatedChoices low r hr]
    have bound : ∀ x ∈ r ::ₘ low.val, x < M := by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hlow _ hr
      · exact hlow _ hx
    convert peakCard M (r ::ₘ low.val) 0 bound using 2
    simp [Multiset.replicate_succ, restore]
  unfold countRepeats
  rw [dif_pos h, ← Finset.add_sum_erase s _ hm]
  change (peakWords M (M ::ₘ s.val)).ncard + (∑ r ∈ low, (peakWords M (r ::ₘ s.val)).ncard) = _
  rw [top, Finset.sum_congr rfl lower]
  simp [hcard, Nat.sub_sub]

private lemma countAll (n : ℕ) (hn : 1 < n) :
    a n = n * (2 ^ (n - 2) + (n - 2) * (3 * 2 ^ (n - 3))) := by
  unfold a
  have term (m : Fin n) : countRepeats (Finset.univ.erase m) =
      2 ^ (n - 2) + (n - 2) * (3 * 2 ^ (n - 3)) := by
    have hc : (Finset.univ.erase m).card = n - 1 := by simp
    have hpos : 0 < (Finset.univ.erase m).card := by omega
    rw [countAlphabet _ (Finset.card_pos.mp hpos), hc]
    simp [Nat.sub_sub]
  simp_rw [term]
  simp

end OMA.Hardin

open OMA.S_oeis_a183264 OMA.Hardin

theorem OMA.solution : type_of% @OMA.S_oeis_a183264.main := by
  intro n hn
  rw [countAll n hn]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  cases k with
  | zero => norm_num
  | succ k =>
    have hexp : (↑(k.succ + 2) : ℤ) - 3 = (k : ℤ) := by omega
    rw [hexp, zpow_natCast]
    simp only [show k.succ + 2 - 2 = k + 1 by omega, show k.succ + 2 - 3 = k by omega,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_succ, pow_succ]
    ring
