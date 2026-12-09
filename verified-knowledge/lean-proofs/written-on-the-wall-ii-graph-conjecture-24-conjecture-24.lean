import FormalConjectures.WrittenOnTheWallII.GraphConjecture24
namespace Submission

open SimpleGraph

universe u

/-- The prism `K₇ □ K₂`, on a vertex type in an arbitrary universe. -/
abbrev V : Type u := ULift.{u} (Fin 7) × ULift.{u} (Fin 2)

abbrev GG : SimpleGraph V.{u} := (⊤ : SimpleGraph (ULift.{u} (Fin 7))) □ (⊤ : SimpleGraph (ULift.{u} (Fin 2)))

lemma GG_connected : GG.{u}.Connected := Connected.boxProd connected_top connected_top

lemma GG_dist (x y : V.{u}) :
    GG.dist x y = (if x.1 = y.1 then 0 else 1) + (if x.2 = y.2 then 0 else 1) := by
  unfold SimpleGraph.dist
  rw [edist_boxProd, edist_top, edist_top]
  split_ifs <;> rfl

lemma GG_distEven (v : V.{u}) : distEven GG v = 7 := by
  unfold distEven
  simp only [GG_dist]
  revert v
  decide

lemma GG_b_le : largestInducedBipartiteSubgraphSize GG.{u} ≤ 4 := by
  unfold largestInducedBipartiteSubgraphSize
  apply csSup_le'
  rintro n ⟨s, hs, rfl⟩
  obtain ⟨c, hc⟩ := (induce_isBipartite_iff_exists_coloring GG s).mp hs
  have h := Finset.card_le_card_of_injOn (fun x : V.{u} => (x.2, c x))
    (t := (Finset.univ : Finset (ULift.{u} (Fin 2) × Fin 2)))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
      intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      by_contra hne
      have h1 : x.1 ≠ y.1 := fun h => hne (Prod.ext h hxy.1)
      exact hc x hx y hy (by simp [h1, hxy.1]) hxy.2)
  simpa using h

lemma GG_L : 2 ≤ indepNeighborsCard GG.{u} (⟨0⟩, ⟨0⟩) := by
  unfold indepNeighborsCard
  have h1 : ((⟨1⟩, ⟨0⟩) : V.{u}) ∈ GG.{u}.neighborSet (⟨0⟩, ⟨0⟩) := by
    simp [boxProd_adj]
  have h2 : ((⟨0⟩, ⟨1⟩) : V.{u}) ∈ GG.{u}.neighborSet (⟨0⟩, ⟨0⟩) := by
    simp [boxProd_adj]
  have hne : (⟨_, h1⟩ : GG.{u}.neighborSet (⟨0⟩, ⟨0⟩)) ≠ ⟨_, h2⟩ := by
    simp
  have ht : (GG.{u}.induce (GG.{u}.neighborSet (⟨0⟩, ⟨0⟩))).IsIndepSet
      ((({⟨_, h1⟩, ⟨_, h2⟩} : Finset (GG.{u}.neighborSet (⟨0⟩, ⟨0⟩)))) : Set _) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [boxProd_adj]
  have := ht.card_le_indepNum
  rwa [Finset.card_pair hne] at this

theorem main : ¬ ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α],
      ∀ (G : SimpleGraph α) (_ : G.Connected),
        let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
        let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
        (maxL : ℝ) + ⌈(minDistEven : ℝ) / 3⌉ ≤ b G := by
  intro h
  have h1 := h (α := V.{u}) GG GG_connected
  simp only at h1
  have himg : (Finset.univ.image (distEven GG.{u})) = {7} := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, GG_distEven]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨⟨⟨0⟩, ⟨0⟩⟩, rfl⟩
  simp only [himg, Finset.min'_singleton] at h1
  have hc : ⌈((7 : ℕ) : ℝ) / 3⌉ = 3 := by
    rw [Int.ceil_eq_iff]; norm_num
  rw [hc] at h1
  have hL : 2 ≤ (Finset.univ.image (fun v => indepNeighborsCard GG.{u} v)).max' (by simp) :=
    le_trans GG_L (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hL' : (2 : ℝ) ≤ ((Finset.univ.image (fun v => indepNeighborsCard GG.{u} v)).max' (by simp) : ℝ) := by
    exact_mod_cast hL
  have hb : b GG.{u} ≤ 4 := by
    unfold b
    exact_mod_cast GG_b_le
  push_cast at h1
  linarith

theorem solution : type_of% @WrittenOnTheWallII.GraphConjecture24.conjecture24 := main

end Submission
