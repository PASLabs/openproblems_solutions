import FormalConjectures.ErdosProblems.«878»
namespace Submission

theorem f_small : ∀ n < 211, Erdos878.f n ≤ 441 := by decide +kernel

theorem solution : type_of% @Erdos878.erdos_878.parts.iii_all := by
  intro h
  have h1 : Erdos878.maxUpTo Erdos878.f 210 ≤ 441 := by
    unfold Erdos878.maxUpTo
    rw [Finset.sup_le_iff]
    intro n hn
    exact f_small n (Finset.mem_range.mp hn)
  have hF : 442 ≤ Erdos878.F 210 := by
    unfold Erdos878.F
    refine Finset.le_sup_of_le (b := ({125, 128, 189} : Finset ℕ)) ?_ (by decide)
    classical
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr (by simp [Finset.insert_subset_iff]), by simp [Finset.insert_subset_iff], ?_, ?_⟩
    · simp [Set.pairwise_insert]
      norm_num
    · intro a ha p hp hpa
      apply hp.dvd_of_dvd_pow (n := 7)
      refine dvd_trans hpa ?_
      simp at ha
      rcases ha with rfl | rfl | rfl <;> norm_num
  have h2 : Erdos878.F 210 ≤ Erdos878.maxUpTo Erdos878.F 210 :=
    Finset.le_sup (Finset.mem_range.mpr (by norm_num))
  rw [h 210] at h1
  omega

end Submission
