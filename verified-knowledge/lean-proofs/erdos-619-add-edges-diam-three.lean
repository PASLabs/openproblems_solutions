import FormalConjectures.ErdosProblems.«619»

namespace Submission

theorem solution : type_of% @Erdos619.erdos_619.variants.add_edges_diam_three := by
  intro V _ G hG hG3
  classical
  have hfin : {H : SimpleGraph V | G ≤ H ∧ H.CliqueFree 3}.Finite := Set.toFinite _
  obtain ⟨H, ⟨hGH, hH3⟩, hmax⟩ := hfin.exists_maximal ⟨G, le_rfl, hG3⟩
  refine ⟨H, hGH, hH3, ?_⟩
  have hmax2 : Maximal (fun K : SimpleGraph V => K.CliqueFree (2 + 1)) H :=
    ⟨hH3, fun K hK hle => hmax ⟨hGH.trans hle, hK⟩ hle⟩
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  by_cases huv : u = v
  · subst huv; simp
  by_cases hadj : H.Adj u v
  · rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj]; norm_num
  obtain ⟨s, hus, hvs, hcu, hcv⟩ := SimpleGraph.exists_of_maximal_cliqueFree_not_adj hmax2 huv hadj
  have hs1 : s.card = 1 := by
    have := hcu.card_eq
    rw [Finset.card_insert_of_notMem hus] at this
    omega
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hs1
  have huw : H.Adj u w := by
    have h := hcu.isClique
    rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair] at h
    exact h (by simpa using hus)
  have hvw : H.Adj v w := by
    have h := hcv.isClique
    rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair] at h
    exact h (by simpa using hvs)
  have := (SimpleGraph.Walk.cons huw (SimpleGraph.Walk.cons hvw.symm SimpleGraph.Walk.nil)).edist_le
  refine this.trans ?_
  simp
  norm_num

end Submission
