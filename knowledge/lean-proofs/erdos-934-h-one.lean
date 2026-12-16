import FormalConjectures.ErdosProblems.«934»
namespace Submission
open Erdos934
theorem star_count {n d : ℕ} {G : SimpleGraph (Fin n)} (hd : ∀ v, (G.neighborSet v).ncard ≤ d)
    (u : Fin n) (h : ∀ a b, G.Adj a b → a = u ∨ b = u) : G.edgeSet.ncard ≤ d := by
  have hs : G.edgeSet ⊆ Set.image (fun x => s(u, x)) (G.neighborSet u) := by
    intro e
    induction e with
    | _ a b =>
      intro he
      rw [SimpleGraph.mem_edgeSet] at he
      rcases h a b he with rfl | rfl
      · exact ⟨b, he, rfl⟩
      · exact ⟨a, he.symm, Sym2.eq_swap⟩
  exact (Set.ncard_le_ncard hs (Set.toFinite _)).trans
    ((Set.ncard_image_le (Set.toFinite _)).trans (hd u))
theorem upper {d : ℕ} (hd2 : d ≠ 2) (n : ℕ) (G : SimpleGraph (Fin n))
    (hd : ∀ v, (G.neighborSet v).ncard ≤ d) (hm : d + 1 ≤ G.edgeSet.ncard) :
    HasFarEdges G 1 := by
  by_contra hf
  have meet : ∀ a b c e, G.Adj a b → G.Adj c e → a = c ∨ a = e ∨ b = c ∨ b = e := by
    intro a b c e h1 h2
    by_contra hcon
    push Not at hcon
    obtain ⟨p1, p2, p3, p4⟩ := hcon
    refine hf ⟨a, b, c, e, h1, h2, ?_⟩
    intro x hx y hy
    have hxy : x ≠ y := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption
    rw [Nat.cast_one, ENat.one_le_iff_ne_zero]
    intro h0
    exact hxy (SimpleGraph.edist_eq_zero_iff.1 h0)
  have nst : ∀ u, ∃ a b, G.Adj a b ∧ a ≠ u ∧ b ≠ u := by
    intro u
    by_contra hcon
    push Not at hcon
    have := star_count hd u (fun a b h => by
      by_cases e : a = u
      · exact Or.inl e
      · exact Or.inr (hcon a b h e))
    omega
  obtain ⟨e, he⟩ : G.edgeSet.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  induction e with
  | _ u v =>
  rw [SimpleGraph.mem_edgeSet] at he
  have hx : ∀ u v, G.Adj u v → ∃ x, G.Adj v x ∧ x ≠ u := by
    intro u v he
    obtain ⟨a, b, hab, ha, hb⟩ := nst u
    rcases meet u v a b he hab with h | h | h | h
    · exact absurd h.symm ha
    · exact absurd h.symm hb
    · subst h; exact ⟨b, hab, hb⟩
    · subst h; exact ⟨a, hab.symm, ha⟩
  obtain ⟨x, hvx, hxu⟩ := hx u v he
  obtain ⟨y, huy, hyv⟩ := hx v u he.symm
  have hxy : x = y := by
    rcases meet v x u y hvx huy with h | h | h | h
    · exact absurd h.symm he.ne
    · exact absurd h.symm hyv
    · exact absurd h hxu
    · exact h
  subst hxy
  have hsub : G.edgeSet ⊆ ({s(u, v), s(v, x), s(u, x)} : Set (Sym2 (Fin n))) := by
    intro e
    induction e with
    | _ a b =>
      intro h
      rw [SimpleGraph.mem_edgeSet] at h
      have m1 := meet _ _ _ _ h he
      have m2 := meet _ _ _ _ h hvx
      have m3 := meet _ _ _ _ h huy
      have n1 := he.ne
      have n2 := hvx.ne
      have n3 := huy.ne
      have n4 := h.ne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
      grind
  have h3 : G.edgeSet.ncard ≤ 3 := by
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    refine (Set.ncard_insert_le _ _).trans ?_
    have := Set.ncard_insert_le s(v, x) ({s(u, x)} : Set (Sym2 (Fin n)))
    rw [Set.ncard_singleton] at this
    omega
  have h2 : 2 ≤ (G.neighborSet u).ncard := by
    have hs : ({v, x} : Set (Fin n)) ⊆ G.neighborSet u := by
      rintro z (rfl | rfl)
      · exact he
      · exact huy
    rw [← Set.ncard_pair hvx.ne]
    exact Set.ncard_le_ncard hs (Set.toFinite _)
  have := hd u
  omega
def star (d : ℕ) : SimpleGraph (Fin (d + 1)) where
  Adj a b := a ≠ b ∧ (a = 0 ∨ b = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
theorem star_edges (d : ℕ) : d ≤ (star d).edgeSet.ncard := by
  have hinj : Function.Injective (fun i : Fin d => s((0 : Fin (d + 1)), i.succ)) := by
    intro i j h
    simpa [Sym2.eq_iff, Fin.succ_ne_zero] using h
  have hs : Set.range (fun i : Fin d => s((0 : Fin (d + 1)), i.succ)) ⊆ (star d).edgeSet := by
    rintro _ ⟨i, rfl⟩
    exact ⟨(Fin.succ_ne_zero i).symm, Or.inl rfl⟩
  have := Set.ncard_le_ncard hs (Set.toFinite _)
  rwa [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin] at this
theorem star_deg (d : ℕ) (v : Fin (d + 1)) : ((star d).neighborSet v).ncard ≤ d := by
  have hs : (star d).neighborSet v ⊆ {v}ᶜ := fun x hx h => hx.1 h.symm
  refine (Set.ncard_le_ncard hs (Set.toFinite _)).trans ?_
  rw [Set.ncard_compl, Nat.card_fin, Set.ncard_singleton]; omega
theorem star_far (d : ℕ) : ¬ HasFarEdges (star d) 1 := by
  rintro ⟨u, v, w, x, h1, h2, h⟩
  have h0 : (0 : Fin (d + 1)) ∈ ({u, v} : Set _) := by
    rcases h1.2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have h0b : (0 : Fin (d + 1)) ∈ ({w, x} : Set _) := by
    rcases h2.2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have := h 0 h0 0 h0b
  simp at this
theorem solution : type_of% @Erdos934.erdos_934.variants.h_one := by
  intro d hd
  refine le_antisymm (h_le (upper hd)) (le_csInf ⟨d + 1, upper hd⟩ ?_)
  intro m hm
  by_contra hlt
  exact star_far d (hm (d + 1) (star d) (star_deg d) (by have := star_edges d; omega))
end Submission
