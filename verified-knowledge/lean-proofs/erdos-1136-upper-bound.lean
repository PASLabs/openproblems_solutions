import FormalConjectures.ErdosProblems.«1136»
namespace Submission
open Filter

lemma count_le (A : Set ℕ) (hA : Erdos1136.AvoidsPowersOfTwo A) (H : ℕ) :
    (A ∩ Set.Iio (2 * H)).ncard ≤ H ∨ ¬ ∃ k, 2 * H = 2 ^ k := by
  by_cases hk : ∃ k, 2 * H = 2 ^ k
  · left
    obtain ⟨k, hk⟩ := hk
    have key := Set.ncard_le_ncard_of_injOn (fun a => if a ≤ H then a else 2 * H - a)
      (t := Set.Iio H) (s := A ∩ Set.Iio (2 * H)) ?_ ?_ (Set.finite_Iio H)
    · simpa using key
    · rintro a ⟨ha, ha2⟩
      simp only [Set.mem_Iio] at ha2 ⊢
      have hne : a ≠ H := by
        rintro rfl
        exact hA a ha a ha k (by omega)
      split_ifs <;> omega
    · rintro a ⟨ha, ha2⟩ b ⟨hb, hb2⟩ hab
      simp only [Set.mem_Iio] at ha2 hb2
      simp only at hab
      by_contra hne
      split_ifs at hab with h1 h2 h2
      · exact hne hab
      · exact hA a ha b hb k (by omega)
      · exact hA a ha b hb k (by omega)
      · omega
  · right; exact hk

theorem solution : type_of% @Erdos1136.erdos_1136.variants.upper_bound := by
  intro A hA
  unfold Set.lowerDensity
  apply Filter.liminf_le_of_frequently_le
  · rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 * 2 ^ N, by have := Nat.lt_two_pow_self (n := N); omega, ?_⟩
    have h := count_le A hA (2 ^ N)
    rcases h with h | h
    · simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
      have hP : (0 : ℝ) < ((2 * 2 ^ N : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hP]
      have : ((A ∩ Set.Iio (2 * 2 ^ N)).ncard : ℝ) ≤ (2 ^ N : ℕ) := by exact_mod_cast h
      push_cast at this ⊢
      linarith
    · exact absurd ⟨N + 1, by ring⟩ h
  · exact ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun b => by
      simp only [Set.partialDensity]; positivity)⟩
end Submission
