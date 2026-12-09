import FormalConjectures.ErdosProblems.«1008»

namespace Submission

open SimpleGraph

lemma finish {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (hF : F ⊆ G.edgeFinset)
    (hfree : (cycleGraph 4).Free (fromEdgeSet (F : Set (Sym2 V))))
    (hm : G.edgeFinset.card ≤ 2 * F.card ^ 2) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧
      (1 / 2 : ℝ) * (G.edgeSet.ncard : ℝ) ^ (1 / 2 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  have hF2 : ∀ e ∈ F, e ∈ G.edgeSet := by
    intro e he
    have := hF he
    simpa using this
  refine ⟨fromEdgeSet (F : Set (Sym2 V)), ?_, hfree, ?_⟩
  · intro a b h
    rw [fromEdgeSet_adj] at h
    exact hF2 _ h.1
  · have hE : (fromEdgeSet (F : Set (Sym2 V))).edgeSet = (F : Set (Sym2 V)) := by
      rw [edgeSet_fromEdgeSet]
      ext e
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, G.not_isDiag_of_mem_edgeSet (hF2 e h)⟩
    rw [hE, Set.ncard_coe_finset, ← coe_edgeFinset, Set.ncard_coe_finset]
    rw [← Real.sqrt_eq_rpow]
    have h4 : G.edgeFinset.card ≤ (2 * F.card) ^ 2 := by nlinarith
    have h5 : ((G.edgeFinset.card : ℕ) : ℝ) ≤ ((2 * F.card : ℕ) : ℝ) ^ 2 := by exact_mod_cast h4
    have h6 := Real.sqrt_le_sqrt h5
    rw [Real.sqrt_sq (by positivity)] at h6
    push_cast at h6
    linarith

theorem solution : type_of% @Erdos1008.erdos_1008.variants.lower_bound := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro V _ G
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨⊥, bot_le, ?_, ?_⟩
    · rintro ⟨g⟩
      exact hV.elim (g.toHom 0)
    · have h : G.edgeSet = ∅ := by
        ext e
        induction e using Sym2.ind with
        | h a b => exact hV.elim a
      simp [h]
  obtain ⟨v, -, hv⟩ := Finset.univ.exists_max_image (fun x => G.degree x) Finset.univ_nonempty
  let S := G.edgeFinset.powerset.filter
    (fun M => ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x, x ∈ e → x ∉ f)
  obtain ⟨M, hMS, hMmax⟩ := S.exists_max_image Finset.card ⟨∅, by simp [S]⟩
  have hMS2 := hMS
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hMS2
  obtain ⟨hMG, hMdisj⟩ := hMS2
  have hcov : ∀ e ∈ G.edgeFinset, ∃ x ∈ e, ∃ f ∈ M, x ∈ f := by
    intro e he
    by_contra hne
    push_neg at hne
    have heM : e ∉ M := by
      intro heM
      exact hne e.out.1 (Sym2.out_fst_mem e) e heM (Sym2.out_fst_mem e)
    have hins : insert e M ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset he hMG, ?_⟩
      intro e1 h1 f1 h2 hne1 x hx1 hx2
      rw [Finset.mem_insert] at h1 h2
      rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
      · exact hne1 rfl
      · exact hne x hx1 f1 h2 hx2
      · exact hne x hx2 e1 h1 hx1
      · exact hMdisj e1 h1 f1 h2 hne1 x hx1 hx2
    have h1 := hMmax _ hins
    have h2 := Finset.card_lt_card (Finset.ssubset_insert heM)
    omega
  let U := Finset.univ.filter (fun x : V => ∃ f ∈ M, x ∈ f)
  have htwo : ∀ f : Sym2 V, (Finset.univ.filter (fun x : V => x ∈ f)).card ≤ 2 := by
    intro f
    induction f using Sym2.ind with
    | h a b =>
      calc (Finset.univ.filter (fun x : V => x ∈ s(a, b))).card ≤ ({a, b} : Finset V).card :=
            Finset.card_le_card (by intro x; simp)
        _ ≤ 2 := Finset.card_le_two
  have hU : U.card ≤ 2 * M.card := by
    calc U.card ≤ (M.biUnion fun f => Finset.univ.filter (fun x : V => x ∈ f)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨f, hf, hxf⟩ := hx
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨f, hf, hxf⟩
      _ ≤ ∑ f ∈ M, (Finset.univ.filter (fun x : V => x ∈ f)).card := Finset.card_biUnion_le
      _ ≤ ∑ f ∈ M, 2 := Finset.sum_le_sum (fun f _ => htwo f)
      _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hm : G.edgeFinset.card ≤ 2 * M.card * G.degree v := by
    calc G.edgeFinset.card ≤ (U.biUnion fun x => G.incidenceFinset x).card := by
          apply Finset.card_le_card
          intro e he
          obtain ⟨x, hxe, f, hf, hxf⟩ := hcov e he
          rw [Finset.mem_biUnion]
          refine ⟨x, ?_, ?_⟩
          · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨f, hf, hxf⟩
          · rw [mem_incidenceFinset]
            exact ⟨by simpa using he, hxe⟩
      _ ≤ ∑ x ∈ U, (G.incidenceFinset x).card := Finset.card_biUnion_le
      _ = ∑ x ∈ U, G.degree x := by simp [card_incidenceFinset_eq_degree]
      _ ≤ ∑ x ∈ U, G.degree v := Finset.sum_le_sum (fun x _ => hv x (Finset.mem_univ x))
      _ = U.card * G.degree v := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * M.card * G.degree v := Nat.mul_le_mul_right _ hU
  by_cases hd : M.card ≤ G.degree v
  · -- star at v
    let F := G.edgeFinset.filter (fun e => v ∈ e)
    have hdeg : G.degree v ≤ F.card := by
      rw [← card_neighborFinset_eq_degree]
      apply Finset.card_le_card_of_injOn (fun w => s(v, w))
      · intro w hw
        have hw2 : G.Adj v w := by simpa using hw
        simp [F, hw2]
      · intro a _ b _ hab
        exact Sym2.congr_right.mp hab
    apply finish G F (Finset.filter_subset _ _)
    · rintro ⟨g⟩
      have a01 := g.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by rw [cycleGraph_adj]; decide)
      have a23 := g.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by rw [cycleGraph_adj]; decide)
      rw [fromEdgeSet_adj] at a01 a23
      have b01 : v = g.toHom 0 ∨ v = g.toHom 1 := by
        have h := a01.1
        simp [F] at h
        exact h.2
      have b23 : v = g.toHom 2 ∨ v = g.toHom 3 := by
        have h := a23.1
        simp [F] at h
        exact h.2
      rcases b01 with h | h <;> rcases b23 with h2 | h2 <;>
        exact absurd (g.injective (h.symm.trans h2)) (by decide)
    · calc G.edgeFinset.card ≤ 2 * M.card * G.degree v := hm
        _ ≤ 2 * F.card * F.card := Nat.mul_le_mul (Nat.mul_le_mul_left _ (hd.trans hdeg)) hdeg
        _ = 2 * F.card ^ 2 := by ring
  · -- matching
    apply finish G M hMG
    · rintro ⟨g⟩
      have a01 := g.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by rw [cycleGraph_adj]; decide)
      have a12 := g.toHom.map_adj (show (cycleGraph 4).Adj 1 2 by rw [cycleGraph_adj]; decide)
      rw [fromEdgeSet_adj] at a01 a12
      have m01 : s(g.toHom 0, g.toHom 1) ∈ M := by simpa using a01.1
      have m12 : s(g.toHom 1, g.toHom 2) ∈ M := by simpa using a12.1
      by_cases heq : s(g.toHom 0, g.toHom 1) = s(g.toHom 1, g.toHom 2)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd (g.injective h) (by decide)
        · exact absurd (g.injective h) (by decide)
      · exact hMdisj _ m01 _ m12 heq (g.toHom 1) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    · have hd2 : G.degree v ≤ M.card := by omega
      calc G.edgeFinset.card ≤ 2 * M.card * G.degree v := hm
        _ ≤ 2 * M.card * M.card := Nat.mul_le_mul_left _ hd2
        _ = 2 * M.card ^ 2 := by ring

end Submission
