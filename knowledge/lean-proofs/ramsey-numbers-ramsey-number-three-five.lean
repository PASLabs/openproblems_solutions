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
theorem arr34 : Arr 3 4 9 := by
  classical
  intro V _ _ C S hS
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq hS
  suffices h : Has C 3 T ∨ Has Cᶜ 4 T from h.imp (has_mono hT) (has_mono hT)
  by_contra hcon
  have hdeg : ∀ v ∈ T, (T.filter (fun x => C.Adj v x)).card = 3 := by
    intro v hv
    have h1 := split C T hv
    have h2 : ¬ (4 ≤ (T.filter (fun x => C.Adj v x)).card ∨ 6 ≤ (T.filter (fun x => Cᶜ.Adj v x)).card) :=
      fun h => hcon (side (k := 2) (l := 3) (arr_two 4) arr33 C T hv h)
    omega
  let H : SimpleGraph V :=
    { Adj := fun a b => C.Adj a b ∧ a ∈ T ∧ b ∈ T
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hH : ∀ v, Odd (H.degree v) ↔ v ∈ T := by
    intro v
    by_cases hv : v ∈ T
    · have : H.neighborFinset v = T.filter (fun x => C.Adj v x) := by
        ext x
        rw [mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hv, h.1⟩⟩
      rw [← card_neighborFinset_eq_degree, this, hdeg v hv]
      exact ⟨fun _ => hv, fun _ => by decide⟩
    · have : H.neighborFinset v = ∅ := by
        ext x
        rw [mem_neighborFinset]
        exact ⟨fun h => absurd h.2.1 hv, fun h => absurd h (Finset.notMem_empty x)⟩
      rw [← card_neighborFinset_eq_degree, this]
      simp [hv]
  have he := H.even_card_odd_degree_vertices
  have e : (Finset.univ.filter (fun v => Odd (H.degree v))) = T := by
    ext v; simp [hH v]
  rw [e, hc] at he
  revert he; decide
theorem arr35 : Arr 3 5 14 :=
  arr_step (k := 2) (l := 4) (arr_two 5) arr34 (by norm_num)
theorem contained_of_has {n k : ℕ} {C : SimpleGraph (Fin n)} {S : Finset (Fin n)} (h : Has C k S) :
    (completeGraph (Fin k)).IsContained C := by
  obtain ⟨t, -, ht⟩ := h
  exact (not_cliqueFree_iff_top_isContained k).1 ht.not_cliqueFree
def W : SimpleGraph (Fin 13) where
  Adj a b := ([1, 5, 8, 12] : List ℕ).contains ((a.val + 13 - b.val) % 13) = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel W.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))
theorem no1 : ∀ a b, W.Adj a b → ∀ c, W.Adj a c → W.Adj b c → False := by decide +kernel
def Q (a b c : Fin 13) : Prop := ∀ d, (a ≠ d ∧ ¬ W.Adj a d) → (b ≠ d ∧ ¬ W.Adj b d) → (c ≠ d ∧ ¬ W.Adj c d) → ∀ e, (a ≠ e ∧ ¬ W.Adj a e) → (b ≠ e ∧ ¬ W.Adj b e) → (c ≠ e ∧ ¬ W.Adj c e) → (d ≠ e ∧ ¬ W.Adj d e) → False
instance (a b c : Fin 13) : Decidable (Q a b c) := by unfold Q; infer_instance
theorem no2 : ∀ a b, (a ≠ b ∧ ¬ W.Adj a b) → ∀ c, (a ≠ c ∧ ¬ W.Adj a c) → (b ≠ c ∧ ¬ W.Adj b c) → Q a b c := by decide +kernel
theorem solution : type_of% @RamseyNumbers.ramsey_number_three_five := by
  have up : 14 ∈ {n : ℕ | ∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin 3)).IsContained C ∨ (completeGraph (Fin 5)).IsContained Cᶜ} := by
    intro C
    exact (arr35 (Fin 14) C Finset.univ (by simp)).imp contained_of_has contained_of_has
  refine le_antisymm (Nat.sInf_le up) (le_csInf ⟨14, up⟩ ?_)
  intro m hm
  by_contra hlt
  have hle : m ≤ 13 := by omega
  let g : Fin m → Fin 13 := Fin.castLE hle
  have hg : Function.Injective g := Fin.castLE_injective hle
  rcases hm (W.comap g) with hf | hf
  · have f := Classical.choice hf
    have w : ∀ i j : Fin 3, i ≠ j → W.Adj (g (f i)) (g (f j)) :=
      fun i j h => f.toHom.map_adj (show (completeGraph (Fin 3)).Adj i j from h)
    exact no1 _ _ (w 0 1 (by decide)) _ (w 0 2 (by decide)) (w 1 2 (by decide))
  · have f := Classical.choice hf
    have w : ∀ i j : Fin 5, i ≠ j → g (f i) ≠ g (f j) ∧ ¬ W.Adj (g (f i)) (g (f j)) := by
      intro i j h
      have := f.toHom.map_adj (show (completeGraph (Fin 5)).Adj i j from h)
      rw [compl_adj] at this
      exact ⟨fun e => this.1 (hg e), this.2⟩
    exact no2 _ _ (w 0 1 (by decide)) _ (w 0 2 (by decide)) (w 1 2 (by decide)) _ (w 0 3 (by decide)) (w 1 3 (by decide)) (w 2 3 (by decide)) _ (w 0 4 (by decide)) (w 1 4 (by decide)) (w 2 4 (by decide)) (w 3 4 (by decide))
end Submission
