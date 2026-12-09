import FormalConjectures.Paper.HallRatioConjecture

namespace Submission

open SimpleGraph

theorem indep_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S T : Finset V)
    (hT : G.IsIndepSet (T : Set V)) :
    (S.filter (fun v => v ∈ T)).card ≤ (G.induce (S : Set V)).indepNum := by
  classical
  let U : Finset (S : Set V) := Finset.univ.filter (fun x => (x : V) ∈ T)
  have hU : (G.induce (S : Set V)).IsIndepSet (U : Set (S : Set V)) := by
    intro x hx y hy hne
    simp only [U, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
    rw [SimpleGraph.induce_adj]
    exact hT hx hy (fun h => hne (Subtype.ext h))
  have hcard : (S.filter (fun v => v ∈ T)) = U.map (Function.Embedding.subtype _) := by
    ext v
    simp [U]
    tauto
  rw [hcard, Finset.card_map]
  exact hU.card_le_indepNum

theorem solution : type_of% @HallRatioConjecture.hall_ratio_conjecture.variants.hallRatio_le_fractionalChromaticNumber := by
  intro V _ _ G
  classical
  unfold HallRatioConjecture.hallRatio
  apply Real.sSup_le _ (fractionalChromaticNumber_nonneg G)
  rintro r ⟨S, hS, rfl⟩
  apply le_csInf (fractionalColoringWeights_nonempty G)
  rintro t ⟨w, hw, rfl⟩
  by_cases ha : ((G.induce (S : Set V)).indepNum : ℝ) = 0
  · rw [ha, div_zero]
    exact Finset.sum_nonneg fun T _ => hw.nonneg T
  have hapos : (0 : ℝ) < (G.induce (S : Set V)).indepNum :=
    lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm ha)
  rw [div_le_iff₀ hapos]
  calc (S.card : ℝ) = ∑ v ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ S, ∑ T ∈ (Finset.univ : Finset (Finset V)).filter (fun T => v ∈ T), w T :=
        Finset.sum_le_sum fun v _ => hw.cover v
    _ = ∑ v ∈ S, ∑ T : Finset V, if v ∈ T then w T else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_filter]
    _ = ∑ T : Finset V, ∑ v ∈ S, if v ∈ T then w T else 0 := Finset.sum_comm
    _ = ∑ T : Finset V, ((S.filter (fun v => v ∈ T)).card : ℝ) * w T := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ T : Finset V, ((G.induce (S : Set V)).indepNum : ℝ) * w T := by
        refine Finset.sum_le_sum fun T _ => ?_
        by_cases h0 : w T = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast indep_le G S T (hw.indep T h0))
            (hw.nonneg T)
    _ = (∑ T : Finset V, w T) * (G.induce (S : Set V)).indepNum := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun T _ => mul_comm _ _

end Submission
