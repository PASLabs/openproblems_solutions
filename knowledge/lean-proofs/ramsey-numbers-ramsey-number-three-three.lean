import FormalConjectures.Wikipedia.RamseyNumbers
namespace Submission
open SimpleGraph
def Has {V : Type} (C : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop :=
  ∃ t ⊆ S, C.IsNClique k t
def Arr (k l a : ℕ) : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V]
  (C : SimpleGraph V) (S : Finset V), a ≤ S.card → Has C k S ∨ Has Cᶜ l S
theorem arr_symm {k l a : ℕ} (h : Arr k l a) : Arr l k a := by
  intro V _ _ C S hS
  have := h V Cᶜ S hS
  rw [compl_compl] at this
  exact this.symm
theorem arr_two (l : ℕ) : Arr 2 l l := by
  intro V _ _ C S hS
  by_cases h : ∃ a ∈ S, ∃ b ∈ S, C.Adj a b
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    left
    refine ⟨{a, b}, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [isNClique_iff]
      refine ⟨?_, Finset.card_pair hab.ne⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hab.symm
      · exact absurd rfl hxy
  · push Not at h
    right
    obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq hS
    refine ⟨t, ht, ?_⟩
    rw [isNClique_iff]
    refine ⟨?_, hc⟩
    intro x hx y hy hxy
    rw [compl_adj]
    exact ⟨hxy, h x (ht hx) y (ht hy)⟩
theorem has_insert {V : Type} [DecidableEq V] {C : SimpleGraph V} {k : ℕ} {S N : Finset V} {v : V}
    (hv : v ∈ S) (hN : N ⊆ S) (hadj : ∀ x ∈ N, C.Adj v x) (h : Has C k N) : Has C (k + 1) S := by
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨insert v t, Finset.insert_subset hv (ht.trans hN),
    hc.insert (fun b hb => hadj b (ht hb))⟩
theorem has_mono {V : Type} {C : SimpleGraph V} {k : ℕ} {S N : Finset V} (hN : N ⊆ S)
    (h : Has C k N) : Has C k S := by
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨t, ht.trans hN, hc⟩
theorem split {V : Type} [Fintype V] [DecidableEq V] (C : SimpleGraph V) [DecidableRel C.Adj]
    (S : Finset V) {v : V} (hv : v ∈ S) :
    (S.filter (fun x => C.Adj v x)).card + (S.filter (fun x => Cᶜ.Adj v x)).card + 1 = S.card := by
  have e : (S.erase v).filter (fun x => C.Adj v x) = S.filter (fun x => C.Adj v x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
  have e2 : (S.erase v).filter (fun x => ¬ C.Adj v x) = S.filter (fun x => Cᶜ.Adj v x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase, compl_adj]
    exact ⟨fun h => ⟨h.1.2, h.1.1.symm, h.2⟩, fun h => ⟨⟨h.2.1.symm, h.1⟩, h.2.2⟩⟩
  rw [← e, ← e2, Finset.card_filter_add_card_filter_not, Finset.card_erase_add_one hv]
theorem side {k l a b : ℕ} (h1 : Arr k (l + 1) a) (h2 : Arr (k + 1) l b)
    {V : Type} [Fintype V] [DecidableEq V] (C : SimpleGraph V) [DecidableRel C.Adj]
    (S : Finset V) {v : V} (hv : v ∈ S)
    (h : a ≤ (S.filter (fun x => C.Adj v x)).card ∨ b ≤ (S.filter (fun x => Cᶜ.Adj v x)).card) :
    Has C (k + 1) S ∨ Has Cᶜ (l + 1) S := by
  rcases h with h | h
  · rcases h1 V C _ h with h | h
    · exact Or.inl (has_insert hv (Finset.filter_subset _ _)
        (fun x hx => (Finset.mem_filter.1 hx).2) h)
    · exact Or.inr (has_mono (Finset.filter_subset _ _) h)
  · rcases h2 V C _ h with h | h
    · exact Or.inl (has_mono (Finset.filter_subset _ _) h)
    · exact Or.inr (has_insert hv (Finset.filter_subset _ _)
        (fun x hx => (Finset.mem_filter.1 hx).2) h)
theorem arr_step {k l a b : ℕ} (h1 : Arr k (l + 1) a) (h2 : Arr (k + 1) l b) (hab : 0 < a + b) :
    Arr (k + 1) (l + 1) (a + b) := by
  classical
  intro V _ _ C S hS
  obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have := split C S hv
  exact side h1 h2 C S hv (by omega)
theorem arr33 : Arr 3 3 6 := arr_step (k := 2) (l := 2) (arr_two 3) (arr_symm (arr_two 3)) (by norm_num)
theorem contained_of_has {n k : ℕ} {C : SimpleGraph (Fin n)} {S : Finset (Fin n)} (h : Has C k S) :
    (completeGraph (Fin k)).IsContained C := by
  obtain ⟨t, -, ht⟩ := h
  exact (not_cliqueFree_iff_top_isContained k).1 ht.not_cliqueFree
def W : SimpleGraph (Fin 5) where
  Adj a b := ([1, 4] : List ℕ).contains ((a.val + 5 - b.val) % 5) = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel W.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))
theorem no1 : ∀ a b, W.Adj a b → ∀ c, W.Adj a c → W.Adj b c → False := by decide +kernel
theorem no2 : ∀ a b, (a ≠ b ∧ ¬ W.Adj a b) → ∀ c, (a ≠ c ∧ ¬ W.Adj a c) → (b ≠ c ∧ ¬ W.Adj b c) → False := by decide +kernel
theorem solution : type_of% @RamseyNumbers.ramsey_number_three_three := by
  have up : 6 ∈ {n : ℕ | ∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin 3)).IsContained C ∨ (completeGraph (Fin 3)).IsContained Cᶜ} := by
    intro C
    exact (arr33 (Fin 6) C Finset.univ (by simp)).imp contained_of_has contained_of_has
  refine le_antisymm (Nat.sInf_le up) (le_csInf ⟨6, up⟩ ?_)
  intro m hm
  by_contra hlt
  have hle : m ≤ 5 := by omega
  let g : Fin m → Fin 5 := Fin.castLE hle
  have hg : Function.Injective g := Fin.castLE_injective hle
  rcases hm (W.comap g) with hf | hf
  · have f := Classical.choice hf
    have w : ∀ i j : Fin 3, i ≠ j → W.Adj (g (f i)) (g (f j)) :=
      fun i j h => f.toHom.map_adj (show (completeGraph (Fin 3)).Adj i j from h)
    exact no1 _ _ (w 0 1 (by decide)) _ (w 0 2 (by decide)) (w 1 2 (by decide))
  · have f := Classical.choice hf
    have w : ∀ i j : Fin 3, i ≠ j → g (f i) ≠ g (f j) ∧ ¬ W.Adj (g (f i)) (g (f j)) := by
      intro i j h
      have := f.toHom.map_adj (show (completeGraph (Fin 3)).Adj i j from h)
      rw [compl_adj] at this
      exact ⟨fun e => this.1 (hg e), this.2⟩
    exact no2 _ _ (w 0 1 (by decide)) _ (w 0 2 (by decide)) (w 1 2 (by decide))
end Submission
