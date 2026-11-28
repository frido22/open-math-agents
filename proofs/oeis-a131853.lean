import OMAStatements.S_oeis_a131853

namespace OMA.GaussianDigits

open OMA.S_oeis_a131853

/-- Substitution of 2 for `i` preserves the digit polynomial modulo 5. -/
private lemma residue (n : ℕ) : ∃ k : ℤ, (n : ℤ) = (z n).re + 2 * (z n).im + 5 * k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨0, by rw [z, dif_pos rfl]; rfl⟩
    obtain ⟨k, hk⟩ := ih (n / 2) (by omega)
    refine ⟨2 * k + (z (n / 2)).im, ?_⟩
    rw [z, dif_neg hn]
    change (n : ℤ) = ↑(n % 2) - (z (n / 2)).im + 2 * (z (n / 2)).re +
      5 * (2 * k + (z (n / 2)).im)
    omega

end OMA.GaussianDigits

open OMA.S_oeis_a131853 OMA.GaussianDigits

theorem OMA.solution : type_of% @OMA.S_oeis_a131853.main := by
  intro n zero
  obtain ⟨k, eq⟩ := residue n
  rw [zero] at eq
  change (n : ℤ) = 0 + 2 * 0 + 5 * k at eq
  omega
