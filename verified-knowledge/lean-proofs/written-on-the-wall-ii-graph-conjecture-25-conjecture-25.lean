import FormalConjectures.WrittenOnTheWallII.GraphConjecture25
namespace Submission

open SimpleGraph

universe u

/-- The prism `K₆ □ K₂`, on a vertex type in an arbitrary universe. -/
abbrev V : Type u := ULift.{u} (Fin 6) × ULift.{u} (Fin 2)

abbrev GG : SimpleGraph V.{u} := (⊤ : SimpleGraph (ULift.{u} (Fin 6))) □ (⊤ : SimpleGraph (ULift.{u} (Fin 2)))

lemma GG_connected : GG.{u}.Connected := Connected.boxProd connected_top connected_top

lemma GG_dist (x y : V.{u}) :
    GG.dist x y = (if x.1 = y.1 then 0 else 1) + (if x.2 = y.2 then 0 else 1) := by
  unfold SimpleGraph.dist
  rw [edist_boxProd, edist_top, edist_top]
  split_ifs <;> rfl

lemma GG_distEven (v : V.{u}) : distEven GG v = 6 := by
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

theorem main : ¬ ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α],
      ∀ (G : SimpleGraph α) (_ : G.Connected),
        let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
        2 * ⌈(1 + (minDistEven : ℝ)) / 3⌉ ≤ (b G : ℝ) := by
  intro h
  have h1 := h (α := V.{u}) GG GG_connected
  simp only at h1
  have himg : (Finset.univ.image (distEven GG.{u})) = {6} := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, GG_distEven]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨⟨⟨0⟩, ⟨0⟩⟩, rfl⟩
  simp only [himg, Finset.min'_singleton] at h1
  have hc : ⌈(1 + ((6 : ℕ) : ℝ)) / 3⌉ = 3 := by
    rw [Int.ceil_eq_iff]; norm_num
  rw [hc] at h1
  have hb : b GG.{u} ≤ 4 := by
    unfold b
    exact_mod_cast GG_b_le
  norm_num at h1
  linarith

theorem solution : type_of% @WrittenOnTheWallII.GraphConjecture25.conjecture25 := main

end Submission
