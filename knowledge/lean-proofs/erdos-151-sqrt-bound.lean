import FormalConjectures.ErdosProblems.«151»
namespace Submission
open SimpleGraph Finset
lemma indep_big {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : ℕ) (hd : ∀ v, G.degree v < s) :
    ∀ U : Finset V, ∃ J ⊆ U, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) ∧ U.card ≤ s * J.card := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    · set R := insert v (G.neighborFinset v) with hR
      obtain ⟨J, hJU, hJi, hJc⟩ := ih (U \ R)
        ((Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr ⟨v, hv, by simp [hR]⟩)
      have hvJ : v ∉ J := fun h => by have := hJU h; simp [hR] at this
      have hnb : ∀ b ∈ J, ¬ G.Adj v b := fun b hb hvb => by
        have := hJU hb; simp [hR, hvb] at this
      refine ⟨insert v J, Finset.insert_subset hv (hJU.trans Finset.sdiff_subset), ?_, ?_⟩
      · intro a ha b hb
        rw [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact G.irrefl
        · exact hnb b hb
        · exact fun h => hnb a ha h.symm
        · exact hJi a ha b hb
      · rw [Finset.card_insert_of_notMem hvJ]
        have h1 := Finset.card_le_card_sdiff_add_card (s := U) (t := R)
        have h2 : R.card ≤ G.degree v + 1 := by
          rw [hR, ← card_neighborFinset_eq_degree]; exact Finset.card_insert_le _ _
        have h3 := hd v
        nlinarith
theorem solution : type_of% @Erdos151.erdos_151.variants.sqrt_bound := by
  intro n G
  classical
  set s := Nat.sqrt n with hs
  suffices h : ∃ I : Finset (Fin n), s ≤ I.card ∧
      ∀ S : Finset (Fin n), G.IsBigMaximalClique S → ¬ S ⊆ I by
    obtain ⟨I, hI, hS⟩ := h
    have hT : G.IsCliqueTransversal (Finset.univ \ I) := by
      intro S hS2
      by_contra hc
      push_neg at hc
      apply hS S hS2
      intro x hx
      by_contra hxI
      exact hc x hx (by simp [hxI])
    unfold cliqueTransversalNumber
    have hm : (univ \ I).card ∈ {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k} := ⟨_, hT, rfl⟩
    refine (Nat.sInf_le hm).trans ?_
    rw [Finset.card_univ_diff, Fintype.card_fin]
    omega
  by_cases hv : ∃ v, s ≤ G.degree v
  · obtain ⟨v, hv⟩ := hv
    refine ⟨G.neighborFinset v, by rwa [card_neighborFinset_eq_degree], fun S hS hsub => ?_⟩
    have hvS : v ∉ S := fun h => by simpa using hsub h
    have hcl : G.IsClique ((insert v S : Finset _) : Set (Fin n)) := by
      rw [Finset.coe_insert]
      exact hS.1.prop.insert (fun b hb _ => by simpa using hsub hb)
    exact hvS (hS.1.2 hcl (Finset.subset_insert v S) (Finset.mem_insert_self v S))
  · push_neg at hv
    obtain ⟨J, -, hJi, hJc⟩ := indep_big G s hv Finset.univ
    refine ⟨J, ?_, fun S hS hsub => ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin] at hJc
      have h1 := Nat.sqrt_le n
      rw [← hs] at h1
      by_contra hlt
      push_neg at hlt
      nlinarith
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS.2
      exact hJi a (hsub ha) b (hsub hb) (hS.1.prop ha hb hab)
end Submission
