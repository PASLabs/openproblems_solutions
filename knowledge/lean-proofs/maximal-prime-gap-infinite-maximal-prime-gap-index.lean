import FormalConjectures.Wikipedia.MaximalPrimeGap
namespace Submission

lemma gap_big (G : ℕ) : ∃ n, G < primeGap n := by
  classical
  have hX : 1 ≤ (G + 1).factorial := Nat.factorial_pos _
  have hex : ∃ n, (G + 1).factorial + 1 < Nat.nth Nat.Prime (n + 1) :=
    ⟨(G + 1).factorial + 1, lt_of_lt_of_le (Nat.lt_succ_self _)
      ((Nat.nth_strictMono Nat.infinite_setOf_prime).id_le _)⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.nth Nat.Prime (Nat.find hex) ≤ (G + 1).factorial + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, Nat.nth_prime_zero_eq_two]; omega
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      omega
  have hp := Nat.prime_nth_prime (Nat.find hex + 1)
  have h3 : (G + 1).factorial + G + 2 ≤ Nat.nth Nat.Prime (Nat.find hex + 1) := by
    by_contra hc
    push_neg at hc
    obtain ⟨j, hj1, hj2, hq⟩ : ∃ j, 2 ≤ j ∧ j ≤ G + 1 ∧
        Nat.nth Nat.Prime (Nat.find hex + 1) = (G + 1).factorial + j :=
      ⟨Nat.nth Nat.Prime (Nat.find hex + 1) - (G + 1).factorial, by omega, by omega, by omega⟩
    have hjX : j ∣ (G + 1).factorial := Nat.dvd_factorial (by omega) hj2
    rw [hq] at hp
    rcases hp.eq_one_or_self_of_dvd j (dvd_add hjX dvd_rfl) with h | h <;> omega
  exact ⟨Nat.find hex, by unfold primeGap; omega⟩

theorem solution : type_of% @MaximalPrimeGap.infinite_maximalPrimeGapIndex := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hex : ∃ n, (Finset.range (N + 1)).sup primeGap < primeGap n := gap_big _
  have hn := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, primeGap m ≤ (Finset.range (N + 1)).sup primeGap :=
    fun m hm => not_lt.1 (Nat.find_min hex hm)
  refine ⟨Nat.find hex, fun m hm => lt_of_le_of_lt (hmin m hm) hn, ?_⟩
  by_contra h
  push_neg at h
  exact absurd (Finset.le_sup (f := primeGap) (Finset.mem_range.2 (by omega))) (not_le.2 hn)
end Submission
