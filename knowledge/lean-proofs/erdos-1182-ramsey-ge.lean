import FormalConjectures.ErdosProblems.«1182»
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

lemma embed_indep {n N : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
    (I : Finset (Fin N)) (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ C.Adj a b) (hc : n ≤ I.card) :
    G.IsContained Cᶜ := by
  obtain ⟨J, hJI, hJc⟩ := Finset.exists_subset_card_eq hc
  let f := J.orderEmbOfFin hJc
  refine ⟨⟨⟨fun i => f i, fun {u v} huv => ?_⟩, f.injective⟩⟩
  rw [compl_adj]
  exact ⟨fun h => G.ne_of_adj huv (f.injective h),
    hI _ (hJI (J.orderEmbOfFin_mem hJc u)) _ (hJI (J.orderEmbOfFin_mem hJc v))⟩

theorem solution : type_of% @Erdos1182.erdos_1182.variants.ramsey_ge := by
  intro n G hG
  classical
  have hn : 1 ≤ n := by
    obtain ⟨v⟩ := hG.nonempty
    exact Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact v.elim0)
  unfold SimpleGraph.graphRamsey
  refine le_csInf ⟨n * n, ?_⟩ ?_
  · intro C
    by_cases hv : ∃ v, n ≤ C.degree v
    · obtain ⟨v, hv⟩ := hv
      by_cases hadj : ∃ u ∈ C.neighborFinset v, ∃ w ∈ C.neighborFinset v, C.Adj u w
      · left
        obtain ⟨u, hu, w, hw, huw⟩ := hadj
        rw [mem_neighborFinset] at hu hw
        have h1 := C.ne_of_adj hu
        have h2 := C.ne_of_adj hw
        have h3 := C.ne_of_adj huw
        refine ⟨⟨⟨![v, u, w], fun {a b} hab => ?_⟩, ?_⟩⟩
        · rw [top_adj] at hab
          fin_cases a <;> fin_cases b <;> simp_all [C.adj_comm]
        · intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
      · right
        push_neg at hadj
        exact embed_indep G C _ hadj (by rwa [card_neighborFinset_eq_degree])
    · right
      push_neg at hv
      obtain ⟨J, -, hJi, hJc⟩ := indep_big C n hv Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at hJc
      exact embed_indep G C J hJi (Nat.le_of_mul_le_mul_left hJc (by omega))
  · intro N hN
    by_contra hlt
    push_neg at hlt
    let C : SimpleGraph (Fin N) :=
      { Adj := fun i j => ¬ ((i.val < n - 1) ↔ (j.val < n - 1))
        symm := ⟨fun i j h h2 => h h2.symm⟩
        loopless := ⟨fun i h => h Iff.rfl⟩ }
    rcases hN C with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
    · have h01 := φ.toHom.map_rel (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by simp)
      have h02 := φ.toHom.map_rel (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by simp)
      have h12 := φ.toHom.map_rel (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by simp)
      simp only [C] at h01 h02 h12
      tauto
    · let p : Fin n → Prop := fun x => (φ.toHom x).val < n - 1
      have hstep : ∀ x y, G.Adj x y → (p x ↔ p y) := by
        intro x y h
        have := φ.toHom.map_rel h
        rw [compl_adj] at this
        simp only [C] at this
        exact not_not.mp this.2
      have hall : ∀ x y, G.Reachable x y → (p x ↔ p y) := by
        intro x y ⟨w⟩
        induction w with
        | nil => exact Iff.rfl
        | cons h w ih => exact (hstep _ _ h).trans ih
      let x0 : Fin n := ⟨0, by omega⟩
      by_cases hs : p x0
      · have := Finset.card_le_card_of_injOn (fun x => (φ.toHom x).val) (s := Finset.univ)
          (t := Finset.range (n - 1))
          (fun x _ => by
            simp only [Finset.coe_range, Set.mem_Iio]
            exact (hall x0 x (hG.preconnected x0 x)).mp hs)
          (fun a _ b _ h => φ.injective (Fin.ext h))
        simp at this
        omega
      · have := Finset.card_le_card_of_injOn (fun x => (φ.toHom x).val) (s := Finset.univ)
          (t := Finset.Ico (n - 1) N)
          (fun x _ => by
            simp only [Finset.coe_Ico, Set.mem_Ico]
            refine ⟨?_, (φ.toHom x).isLt⟩
            have := mt (hall x0 x (hG.preconnected x0 x)).mpr hs
            simp only [p] at this
            omega)
          (fun a _ b _ h => φ.injective (Fin.ext h))
        simp at this
        omega
end Submission
