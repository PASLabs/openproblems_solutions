import FormalConjectures.ErdosProblems.«138»
namespace Submission

theorem solution : type_of% @Erdos138.monoAP_guarantee_set_nonempty := by
  intro r k
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  refine ⟨1 + Fintype.card ι * k, ?_⟩
  intro col
  have hmem : ∀ v : ι → Fin k, 1 + ∑ i, ((v i : ℕ)) ∈ Finset.Icc 1 (1 + Fintype.card ι * k) := by
    intro v
    rw [Finset.mem_Icc]
    refine ⟨by omega, ?_⟩
    have : ∑ i, ((v i : ℕ)) ≤ ∑ _i : ι, k := Finset.sum_le_sum (fun i _ => (v i).isLt.le)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    omega
  obtain ⟨l, c, hl⟩ := hι (fun v => col ⟨_, hmem v⟩)
  set d := (Finset.univ.filter (fun i => l.idxFun i = none)).card with hd_def
  set b := 1 + ∑ i, ((l.idxFun i).map Fin.val).getD 0 with hb_def
  have key : ∀ j : Fin k, 1 + ∑ i, ((l j i : Fin k) : ℕ) = b + j * d := by
    intro j
    have h1 : ∀ i, ((l j i : Fin k) : ℕ) =
        ((l.idxFun i).map Fin.val).getD 0 + if l.idxFun i = none then (j : ℕ) else 0 := by
      intro i
      rcases h : l.idxFun i with _ | y <;> simp [h]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero,
      Finset.sum_const, smul_eq_mul, hb_def, hd_def]
    ring
  have hd : 0 < d := Finset.card_pos.mpr ⟨l.proper.choose, by simp [l.proper.choose_spec]⟩
  refine ⟨c, Set.range (fun j : Fin k => (⟨_, hmem (l j)⟩ : (Finset.Icc 1 (1 + Fintype.card ι * k) : Set ℕ))), ?_, ?_⟩
  · have himg : Set.image (fun x : (Finset.Icc 1 (1 + Fintype.card ι * k) : Set ℕ) => x.1)
        (Set.range (fun j : Fin k => (⟨_, hmem (l j)⟩ : (Finset.Icc 1 (1 + Fintype.card ι * k) : Set ℕ))))
        = Set.range (fun j : Fin k => b + (j : ℕ) * d) := by
      rw [← Set.range_comp]
      congr 1
      funext j
      exact key j
    rw [himg]
    have hinj : Function.Injective (fun j : Fin k => b + (j : ℕ) * d) := by
      intro x y hxy
      simp only [add_right_inj] at hxy
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd hxy)
    refine ⟨b, d, ?_, ?_⟩
    · rw [ENat.card_congr (Equiv.ofInjective _ hinj).symm]
      simp
    · ext x
      simp only [Set.mem_range, Set.mem_setOf_eq, smul_eq_mul]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j, by exact_mod_cast j.isLt, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨⟨n, by exact_mod_cast hn⟩, rfl⟩
  · rintro m ⟨j, rfl⟩
    exact hl j

end Submission
