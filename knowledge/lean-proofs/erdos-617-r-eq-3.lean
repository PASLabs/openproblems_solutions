import FormalConjectures.ErdosProblems.«617»

namespace Submission

open Classical

private lemma card_sdiff_ge {α : Type*} [DecidableEq α] (s t : Finset α) :
    s.card - t.card ≤ (s \ t).card := by
  have h1 : s ⊆ (s \ t) ∪ t := fun x hx => by
    by_cases ht : x ∈ t <;> simp [hx, ht]
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  omega

private lemma card_sdiff_add {α : Type*} [DecidableEq α] {s t : Finset α} (h : t ⊆ s) :
    (s \ t).card + t.card = s.card := by
  have hd : Disjoint (s \ t) t := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp hx1).2 hx2
  rw [← Finset.card_union_of_disjoint hd, Finset.sdiff_union_of_subset h]

private lemma sum_card_inter_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (s t : Finset V) :
    ∑ v ∈ s, (G.neighborFinset v ∩ t).card = ∑ w ∈ t, (G.neighborFinset w ∩ s).card := by
  have h_eq : ∀ (A B : Finset V),
      ∑ v ∈ A, (G.neighborFinset v ∩ B).card = ∑ v ∈ A, ∑ w ∈ B, if G.Adj v w then 1 else 0 := by
    intro A B
    refine Finset.sum_congr rfl fun v _ => ?_
    have hset : G.neighborFinset v ∩ B = B.filter (fun w => G.Adj v w) := by
      ext w
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
    rw [hset, Finset.card_filter]
  rw [h_eq s t, h_eq t s, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [G.adj_comm]

private def colorGraph {V : Type*} (coloring : Sym2 V → Fin 3) (c : Fin 3) : SimpleGraph V where
  Adj u v := u ≠ v ∧ coloring s(u, v) = c
  symm := ⟨by
    intro _ _ h
    exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨by
    intro _ h
    exact h.1 rfl⟩

private def NoMissing4 (V : Type*) [Fintype V] [DecidableEq V]
    (coloring : Sym2 V → Fin 3) : Prop :=
  ∀ S : Finset V, S.card = 4 → ∀ k : Fin 3, ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ coloring s(u, v) = k

private lemma no_indep4_of_noMissing4 {V : Type*} [Fintype V] [DecidableEq V]
    {coloring : Sym2 V → Fin 3} (hnm : NoMissing4 V coloring) (c : Fin 3)
    {S : Finset V} (hS : 4 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, (colorGraph coloring c).Adj u v := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨u, hu, v, hv, hne, hcol⟩ := hnm T hT c
  exact ⟨u, hTS hu, v, hTS hv, hne, hcol⟩

private lemma no_k4_of_noMissing4 {V : Type*} [Fintype V] [DecidableEq V]
    {coloring : Sym2 V → Fin 3} (hnm : NoMissing4 V coloring) (c : Fin 3)
    {S : Finset V} (hS : 4 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ (colorGraph coloring c).Adj u v := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨u, hu, v, hv, hne, hcol⟩ := hnm T hT (c + 1)
  refine ⟨u, hTS hu, v, hTS hv, hne, fun hadj => ?_⟩
  have h1 : c + 1 ≠ c := by fin_cases c <;> decide
  exact h1 (hcol.symm.trans hadj.2)

private lemma deg_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 10) {coloring : Sym2 V → Fin 3} (hnm : NoMissing4 V coloring)
    (v : V) (c : Fin 3) :
    3 ≤ ((colorGraph coloring c).neighborFinset v).card := by
  let G := colorGraph coloring c
  by_contra hlt
  have h2 : (G.neighborFinset v).card ≤ 2 := by
    change ((colorGraph coloring c).neighborFinset v).card ≤ 2
    omega
  let M : Finset V := Finset.univ \ insert v (G.neighborFinset v)
  have hMcard : 7 ≤ M.card := by
    have h_ins : (insert v (G.neighborFinset v)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by omega)
    have := card_sdiff_ge Finset.univ (insert v (G.neighborFinset v))
    rw [Finset.card_univ, hV] at this
    change 7 ≤ (Finset.univ \ insert v (G.neighborFinset v)).card
    omega
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hMcard
  have hW_mem : ∀ w : W, w.1 ≠ v ∧ ¬ G.Adj v w.1 := by
    intro w
    have hwM : w.1 ∈ M := hWsub w.2
    have hnot : w.1 ∉ insert v (G.neighborFinset v) := (Finset.mem_sdiff.mp hwM).2
    simp only [Finset.mem_insert, G.mem_neighborFinset, not_or] at hnot
    exact hnot
  let H : SimpleGraph W :=
    { Adj := fun x y => x ≠ y ∧ coloring s(x.1, y.1) ≠ c
      symm := ⟨by
        intro _ _ h
        exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨by
        intro _ h
        exact h.1 rfl⟩ }
  have hH_trifree : ∀ x y z : W, ¬ (H.Adj x y ∧ H.Adj y z ∧ H.Adj x z) := by
    rintro x y z ⟨hxy, hyz, hxz⟩
    have h_ne1 : x.1 ≠ y.1 := fun h => hxy.1 (Subtype.ext h)
    have h_ne2 : y.1 ≠ z.1 := fun h => hyz.1 (Subtype.ext h)
    have h_ne3 : x.1 ≠ z.1 := fun h => hxz.1 (Subtype.ext h)
    have hvx := (hW_mem x).1
    have hvy := (hW_mem y).1
    have hvz := (hW_mem z).1
    have hQcard : ({v, x.1, y.1, z.1} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hvx.symm, hvy.symm, hvz.symm]),
        Finset.card_insert_of_notMem (by simp [h_ne1, h_ne3]),
        Finset.card_pair h_ne2]
    obtain ⟨p, hp, q, hq, hpq, hcol⟩ := hnm {v, x.1, y.1, z.1} hQcard c
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hpq
      | exact (hW_mem x).2 ⟨hvx.symm, hcol⟩
      | exact (hW_mem x).2 ⟨hvx.symm, by rw [Sym2.eq_swap]; exact hcol⟩
      | exact (hW_mem y).2 ⟨hvy.symm, hcol⟩
      | exact (hW_mem y).2 ⟨hvy.symm, by rw [Sym2.eq_swap]; exact hcol⟩
      | exact (hW_mem z).2 ⟨hvz.symm, hcol⟩
      | exact (hW_mem z).2 ⟨hvz.symm, by rw [Sym2.eq_swap]; exact hcol⟩
      | exact hxy.2 hcol
      | exact hxy.2 (by rw [Sym2.eq_swap]; exact hcol)
      | exact hyz.2 hcol
      | exact hyz.2 (by rw [Sym2.eq_swap]; exact hcol)
      | exact hxz.2 hcol
      | exact hxz.2 (by rw [Sym2.eq_swap]; exact hcol)
  have hH_deg_le : ∀ w : W, H.degree w ≤ 3 := by
    intro w
    by_contra hlt3
    have h4 : 4 ≤ (H.neighborFinset w).card := by
      change 4 ≤ H.degree w at *; omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h4
    let S' : Finset V := S.image Subtype.val
    have hS'card : S'.card = 4 := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hScard]
    obtain ⟨u, hu, z, hz, huz, hadj_not⟩ := no_k4_of_noMissing4 hnm c hS'card.ge
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    have hwu' : H.Adj w u' := (H.mem_neighborFinset w u').mp (hSsub hu')
    have hwz' : H.Adj w z' := (H.mem_neighborFinset w z').mp (hSsub hz')
    have hu'z'_ne : u' ≠ z' := fun h => huz (congrArg Subtype.val h)
    have hnot_H : ¬ H.Adj u' z' := fun hH => hH_trifree w u' z' ⟨hwu', hH, hwz'⟩
    have hcol_c : coloring s(u'.1, z'.1) = c := by
      by_contra hnc
      exact hnot_H ⟨hu'z'_ne, hnc⟩
    exact hadj_not ⟨huz, hcol_c⟩
  have hH_sum_le : ∑ w : W, H.degree w ≤ 21 := by
    calc ∑ w : W, H.degree w
        ≤ ∑ _w : W, 3 := Finset.sum_le_sum fun w _ => hH_deg_le w
      _ = 21 := by simp [Fintype.card_coe, hWcard]
  have h_sub_sum_ge : ∀ k : Fin 3, k ≠ c →
      12 ≤ ∑ w : W, ({ Adj := fun x y => x ≠ y ∧ coloring s(x.1, y.1) = k
                       symm := ⟨by
                         intro _ _ h
                         exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
                       loopless := ⟨by
                         intro _ h
                         exact h.1 rfl⟩ } : SimpleGraph W).degree w := by
    intro k hkc
    let Hk : SimpleGraph W :=
      { Adj := fun x y => x ≠ y ∧ coloring s(x.1, y.1) = k
        symm := ⟨by
          intro _ _ h
          exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
        loopless := ⟨by
          intro _ h
          exact h.1 rfl⟩ }
    have hHk_tri : ∀ x y z : W, ¬ (Hk.Adj x y ∧ Hk.Adj y z ∧ Hk.Adj x z) :=
      fun x y z ⟨h1, h2, h3⟩ => hH_trifree x y z
        ⟨⟨h1.1, by rw [h1.2]; exact hkc⟩,
         ⟨h2.1, by rw [h2.2]; exact hkc⟩,
         ⟨h3.1, by rw [h3.2]; exact hkc⟩⟩
    have hHk_no4 : ∀ S : Finset W, S.card = 4 → ∃ x ∈ S, ∃ y ∈ S, Hk.Adj x y := by
      intro S hScard
      have hS'card : (S.image Subtype.val).card = 4 := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hScard]
      obtain ⟨u, hu, z, hz, huz, hcol⟩ := hnm (S.image Subtype.val) hS'card k
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨x, hx, y, hy, fun h => huz (congrArg Subtype.val h), hcol⟩
    change 12 ≤ ∑ w : W, Hk.degree w
    by_cases hall : ∀ w : W, 2 ≤ Hk.degree w
    · calc 12 ≤ 14 := by omega
        _ = ∑ _w : W, 2 := by simp [Fintype.card_coe, hWcard]
        _ ≤ ∑ w : W, Hk.degree w := Finset.sum_le_sum fun w _ => hall w
    · push_neg at hall
      obtain ⟨x, hx_lt⟩ := hall
      have hx_le : Hk.degree x ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx_le with hx0 | hx1
      · have h_deg0 : Hk.neighborFinset x = ∅ :=
          Finset.card_eq_zero.mp (by change (Hk.neighborFinset x).card = 0 at hx0; exact hx0)
        let U : Finset W := Finset.univ.erase x
        have hUcard : U.card = 6 := by
          change (Finset.univ.erase x).card = 6
          rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_coe,
            hWcard]
        have hU_deg3 : ∀ y ∈ U, 3 ≤ Hk.degree y := by
          intro y hyU
          by_contra hy_lt
          have hy_le : Hk.degree y ≤ 2 := by omega
          let R := U.erase y \ Hk.neighborFinset y
          have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hyU).1
          have hRcard : 3 ≤ R.card := by
            have := card_sdiff_ge (U.erase y) (Hk.neighborFinset y)
            rw [Finset.card_erase_of_mem hyU, hUcard] at this
            change (Hk.neighborFinset y).card ≤ 2 at hy_le
            dsimp [R]
            omega
          have h_nonadj : ∃ z₁ ∈ R, ∃ z₂ ∈ R, z₁ ≠ z₂ ∧ ¬ Hk.Adj z₁ z₂ := by
            by_contra h_all
            push_neg at h_all
            obtain ⟨T, hTR, hTcard⟩ := Finset.exists_subset_card_eq hRcard
            obtain ⟨z₁, hz₁, z₂, hz₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
            obtain ⟨z₃, hz₃⟩ := Finset.exists_mem_ne (by rw [Finset.card_erase_of_mem hz₁, hTcard]; omega : 1 < (T.erase z₁).card) z₂
            have hz₃T : z₃ ∈ T := Finset.mem_of_mem_erase hz₃.1
            have hz₁₃ : z₁ ≠ z₃ := (Finset.mem_erase.mp hz₃.1).1.symm
            have hz₂₃ : z₂ ≠ z₃ := hz₃.2.symm
            exact hHk_tri z₁ z₂ z₃
              ⟨h_all z₁ (hTR hz₁) z₂ (hTR hz₂) h12,
               h_all z₂ (hTR hz₂) z₃ (hTR hz₃T) hz₂₃,
               h_all z₁ (hTR hz₁) z₃ (hTR hz₃T) hz₁₃⟩
          obtain ⟨z₁, hz₁, z₂, hz₂, hz12, hnz12⟩ := h_nonadj
          have hz₁U : z₁ ∈ U.erase y := (Finset.mem_sdiff.mp hz₁).1
          have hz₂U : z₂ ∈ U.erase y := (Finset.mem_sdiff.mp hz₂).1
          have hz₁y : z₁ ≠ y := (Finset.mem_erase.mp hz₁U).1
          have hz₂y : z₂ ≠ y := (Finset.mem_erase.mp hz₂U).1
          have hz₁x : z₁ ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz₁U)).1
          have hz₂x : z₂ ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz₂U)).1
          have hnz_y1 : ¬ Hk.Adj y z₁ := by
            rw [← Hk.mem_neighborFinset]; exact (Finset.mem_sdiff.mp hz₁).2
          have hnz_y2 : ¬ Hk.Adj y z₂ := by
            rw [← Hk.mem_neighborFinset]; exact (Finset.mem_sdiff.mp hz₂).2
          have hnz_x : ∀ w, ¬ Hk.Adj x w := by
            intro w hw
            have : w ∈ Hk.neighborFinset x := (Hk.mem_neighborFinset x w).mpr hw
            rw [h_deg0] at this; exact Finset.notMem_empty w this
          have hQcard : ({x, y, z₁, z₂} : Finset W).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hy_ne_x.symm, hz₁x.symm, hz₂x.symm]),
              Finset.card_insert_of_notMem (by simp [hz₁y.symm, hz₂y.symm]),
              Finset.card_pair hz12]
          obtain ⟨p, hp, q, hq, hadj⟩ := hHk_no4 {x, y, z₁, z₂} hQcard
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
          all_goals first
            | exact Hk.ne_of_adj hadj rfl
            | exact hnz_x _ hadj
            | exact hnz_x _ ((Hk.adj_comm _ _).mp hadj)
            | exact hnz_y1 hadj
            | exact hnz_y1 ((Hk.adj_comm _ _).mp hadj)
            | exact hnz_y2 hadj
            | exact hnz_y2 ((Hk.adj_comm _ _).mp hadj)
            | exact hnz12 hadj
            | exact hnz12 ((Hk.adj_comm _ _).mp hadj)
        obtain ⟨y, hyU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hU_deg3 y hyU)
        have hxS : x ∉ S := fun hxS => by
          have : Hk.Adj y x := (Hk.mem_neighborFinset y x).mp (hSsub hxS)
          have : x ∈ Hk.neighborFinset x := by
            have := (Hk.adj_comm _ _).mp this
            exacts [absurd ((Hk.mem_neighborFinset x y).mpr this) (by rw [h_deg0]; simp)]
          rw [h_deg0] at this; exact Finset.notMem_empty x this
        have hScard4 : (insert x S).card = 4 := by
          rw [Finset.card_insert_of_notMem hxS, hScard]
        obtain ⟨p, hp, q, hq, hadj⟩ := hHk_no4 (insert x S) hScard4
        exfalso
        rcases Finset.mem_insert.mp hp with hp_eq | hpS <;>
        rcases Finset.mem_insert.mp hq with hq_eq | hqS
        · rw [hp_eq, hq_eq] at hadj
          exact Hk.ne_of_adj hadj rfl
        · rw [hp_eq] at hadj
          have : q ∈ Hk.neighborFinset x := (Hk.mem_neighborFinset x q).mpr hadj
          rw [h_deg0] at this; exact Finset.notMem_empty q this
        · rw [hq_eq] at hadj
          have : p ∈ Hk.neighborFinset x := (Hk.mem_neighborFinset x p).mpr ((Hk.adj_comm _ _).mp hadj)
          rw [h_deg0] at this; exact Finset.notMem_empty p this
        · exact hHk_tri y p q
            ⟨(Hk.mem_neighborFinset y p).mp (hSsub hpS), hadj,
             (Hk.mem_neighborFinset y q).mp (hSsub hqS)⟩
      · obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (by change (Hk.neighborFinset x).card = 1 at hx1; exact hx1)
        have hxy_adj : Hk.Adj x y := by
          rw [← Hk.mem_neighborFinset, hy_eq]; exact Finset.mem_singleton_self y
        have hxy_ne : x ≠ y := Hk.ne_of_adj hxy_adj
        have hy_deg : 1 ≤ Hk.degree y := by
          change 1 ≤ (Hk.neighborFinset y).card
          exact Finset.card_pos.mpr ⟨x, (Hk.mem_neighborFinset y x).mpr ((Hk.adj_comm _ _).mp hxy_adj)⟩
        let U : Finset W := (Finset.univ.erase x).erase y
        have hy_er : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy_ne.symm, Finset.mem_univ y⟩
        have hUcard : U.card = 5 := by
          change ((Finset.univ.erase x).erase y).card = 5
          rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem (Finset.mem_univ x),
            Finset.card_univ, Fintype.card_coe, hWcard]
        have hU_deg2 : ∀ u ∈ U, 2 ≤ Hk.degree u := by
          intro u huU
          by_contra hu_lt
          have hu_le : (Hk.neighborFinset u ∩ U).card ≤ 1 := by
            have : (Hk.neighborFinset u ∩ U).card ≤ (Hk.neighborFinset u).card :=
              Finset.card_le_card Finset.inter_subset_left
            change ¬ 2 ≤ (Hk.neighborFinset u).card at hu_lt
            omega
          let R := U.erase u \ (Hk.neighborFinset u ∩ U)
          have hRcard : 3 ≤ R.card := by
            have := card_sdiff_ge (U.erase u) (Hk.neighborFinset u ∩ U)
            rw [Finset.card_erase_of_mem huU, hUcard] at this
            dsimp [R]
            omega
          have h_nonadj : ∃ z₁ ∈ R, ∃ z₂ ∈ R, z₁ ≠ z₂ ∧ ¬ Hk.Adj z₁ z₂ := by
            by_contra h_all
            push_neg at h_all
            obtain ⟨T, hTR, hTcard⟩ := Finset.exists_subset_card_eq hRcard
            obtain ⟨z₁, hz₁, z₂, hz₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
            obtain ⟨z₃, hz₃⟩ := Finset.exists_mem_ne (by rw [Finset.card_erase_of_mem hz₁, hTcard]; omega : 1 < (T.erase z₁).card) z₂
            have hz₃T : z₃ ∈ T := Finset.mem_of_mem_erase hz₃.1
            have hz₁₃ : z₁ ≠ z₃ := (Finset.mem_erase.mp hz₃.1).1.symm
            have hz₂₃ : z₂ ≠ z₃ := hz₃.2.symm
            exact hHk_tri z₁ z₂ z₃
              ⟨h_all z₁ (hTR hz₁) z₂ (hTR hz₂) h12,
               h_all z₂ (hTR hz₂) z₃ (hTR hz₃T) hz₂₃,
               h_all z₁ (hTR hz₁) z₃ (hTR hz₃T) hz₁₃⟩
          obtain ⟨z₁, hz₁, z₂, hz₂, hz12, hnz12⟩ := h_nonadj
          have hz₁U' : z₁ ∈ U.erase u := (Finset.mem_sdiff.mp hz₁).1
          have hz₂U' : z₂ ∈ U.erase u := (Finset.mem_sdiff.mp hz₂).1
          have hz₁u : z₁ ≠ u := (Finset.mem_erase.mp hz₁U').1
          have hz₂u : z₂ ≠ u := (Finset.mem_erase.mp hz₂U').1
          have hz₁U : z₁ ∈ U := Finset.mem_of_mem_erase hz₁U'
          have hz₂U : z₂ ∈ U := Finset.mem_of_mem_erase hz₂U'
          have hu_ne_x : u ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase huU)).1
          have hu_ne_y : u ≠ y := (Finset.mem_erase.mp huU).1
          have hz₁_ne_x : z₁ ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz₁U)).1
          have hz₁_ne_y : z₁ ≠ y := (Finset.mem_erase.mp hz₁U).1
          have hz₂_ne_x : z₂ ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz₂U)).1
          have hz₂_ne_y : z₂ ≠ y := (Finset.mem_erase.mp hz₂U).1
          have hnz_x : ∀ w ∈ ({u, z₁, z₂} : Finset W), ¬ Hk.Adj x w := by
            intro w hw hadj
            have : w ∈ Hk.neighborFinset x := (Hk.mem_neighborFinset x w).mpr hadj
            rw [hy_eq, Finset.mem_singleton] at this
            subst this
            simp [hu_ne_y.symm, hz₁_ne_y.symm, hz₂_ne_y.symm] at hw
          have hnz_u1 : ¬ Hk.Adj u z₁ := by
            intro h
            have hmem : z₁ ∈ Hk.neighborFinset u ∩ U :=
              Finset.mem_inter.mpr ⟨(Hk.mem_neighborFinset u z₁).mpr h, hz₁U⟩
            exact (Finset.mem_sdiff.mp hz₁).2 hmem
          have hnz_u2 : ¬ Hk.Adj u z₂ := by
            intro h
            have hmem : z₂ ∈ Hk.neighborFinset u ∩ U :=
              Finset.mem_inter.mpr ⟨(Hk.mem_neighborFinset u z₂).mpr h, hz₂U⟩
            exact (Finset.mem_sdiff.mp hz₂).2 hmem
          have hQcard : ({x, u, z₁, z₂} : Finset W).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hu_ne_x.symm, hz₁_ne_x.symm, hz₂_ne_x.symm]),
              Finset.card_insert_of_notMem (by simp [hz₁u.symm, hz₂u.symm]),
              Finset.card_pair hz12]
          obtain ⟨p, hp, q, hq, hadj⟩ := hHk_no4 {x, u, z₁, z₂} hQcard
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
          all_goals first
            | exact Hk.ne_of_adj hadj rfl
            | exact hnz_x _ (by simp) hadj
            | exact hnz_x _ (by simp) ((Hk.adj_comm _ _).mp hadj)
            | exact hnz_u1 hadj
            | exact hnz_u1 ((Hk.adj_comm _ _).mp hadj)
            | exact hnz_u2 hadj
            | exact hnz_u2 ((Hk.adj_comm _ _).mp hadj)
            | exact hnz12 hadj
            | exact hnz12 ((Hk.adj_comm _ _).mp hadj)
        have h_sum_split : ∑ w : W, Hk.degree w =
            Hk.degree x + Hk.degree y + ∑ u ∈ U, Hk.degree u := by
          have h_part : Finset.univ = insert x (insert y U) := by
            ext w
            simp only [U, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
            by_cases hwx : w = x <;> by_cases hwy : w = y <;> tauto
          have hx_not : x ∉ insert y U := by
            simp only [U, Finset.mem_insert, Finset.mem_erase, not_or]
            exact ⟨hxy_ne, fun h => h.2.1 rfl⟩
          have hy_not : y ∉ U := by simp [U]
          rw [h_part, Finset.sum_insert hx_not, Finset.sum_insert hy_not, add_assoc]
        have hU_sum : 10 ≤ ∑ u ∈ U, Hk.degree u := by
          calc 10 = ∑ _u ∈ U, 2 := by simp [hUcard]
            _ ≤ ∑ u ∈ U, Hk.degree u := Finset.sum_le_sum hU_deg2
        omega
  let H1 : SimpleGraph W :=
    { Adj := fun x y => x ≠ y ∧ coloring s(x.1, y.1) = c + 1
      symm := ⟨by
        intro _ _ h
        exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨by
        intro _ h
        exact h.1 rfl⟩ }
  let H2 : SimpleGraph W :=
    { Adj := fun x y => x ≠ y ∧ coloring s(x.1, y.1) = c + 2
      symm := ⟨by
        intro _ _ h
        exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨by
        intro _ h
        exact h.1 rfl⟩ }
  have hc1 : c + 1 ≠ c := by fin_cases c <;> decide
  have hc2 : c + 2 ≠ c := by fin_cases c <;> decide
  have hc12 : c + 1 ≠ c + 2 := by fin_cases c <;> decide
  have h_deg_eq : ∀ w : W, H.degree w = H1.degree w + H2.degree w := by
    intro w
    have hunion : H.neighborFinset w = H1.neighborFinset w ∪ H2.neighborFinset w := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union]
      constructor
      · intro ⟨hne, hnc⟩
        have h12 : ∀ a : Fin 3, a ≠ c → a = c + 1 ∨ a = c + 2 :=
          (by decide : ∀ x a : Fin 3, a ≠ x → a = x + 1 ∨ a = x + 2) c
        rcases h12 _ hnc with h | h
        · exact Or.inl ⟨hne, h⟩
        · exact Or.inr ⟨hne, h⟩
      · rintro (⟨hne, h⟩ | ⟨hne, h⟩)
        · exact ⟨hne, by rw [h]; exact hc1⟩
        · exact ⟨hne, by rw [h]; exact hc2⟩
    have hdisj : Disjoint (H1.neighborFinset w) (H2.neighborFinset w) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 := (H1.mem_neighborFinset w z).mp hz1
      have h2 := (H2.mem_neighborFinset w z).mp hz2
      exact hc12 (h1.2.symm.trans h2.2)
    change (H.neighborFinset w).card = (H1.neighborFinset w).card + (H2.neighborFinset w).card
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have h1_ge : 12 ≤ ∑ w : W, H1.degree w := h_sub_sum_ge (c + 1) hc1
  have h2_ge : 12 ≤ ∑ w : W, H2.degree w := h_sub_sum_ge (c + 2) hc2
  have h_tot : ∑ w : W, H.degree w = ∑ w : W, H1.degree w + ∑ w : W, H2.degree w := by
    simp_rw [h_deg_eq, Finset.sum_add_distrib]
  omega

private lemma no_edge_in_N_case {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 10) (G : SimpleGraph V)
    (hreg : ∀ v, G.degree v = 3)
    (hk4 : ∀ S : Finset V, 4 ≤ S.card → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v)
    (halpha : ∀ S : Finset V, 4 ≤ S.card → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v)
    (v : V) (h_edge_N : ∀ u₁ ∈ G.neighborFinset v, ∀ u₂ ∈ G.neighborFinset v, u₁ ≠ u₂ → ¬ G.Adj u₁ u₂) :
    False := by
  let N := G.neighborFinset v
  have hNcard : N.card = 3 := hreg v
  have hv_not_N : v ∉ N := G.notMem_neighborFinset_self v
  let M : Finset V := Finset.univ \ insert v N
  have h_ins_sub : insert v N ⊆ Finset.univ := Finset.subset_univ _
  have hMcard : M.card = 6 := by
    have h1 := card_sdiff_add h_ins_sub
    rw [Finset.card_insert_of_notMem hv_not_N, hNcard, Finset.card_univ, hV] at h1
    change (Finset.univ \ insert v N).card = 6
    omega
  let H : SimpleGraph M :=
    { Adj := fun x y => x ≠ y ∧ ¬ G.Adj x.1 y.1
      symm := ⟨by
        intro _ _ h
        exact ⟨h.1.symm, fun hadj => h.2 ((G.adj_comm _ _).mp hadj)⟩⟩
      loopless := ⟨by
        intro _ h
        exact h.1 rfl⟩ }
  have hH_trifree : ∀ x y z : M, ¬ (H.Adj x y ∧ H.Adj y z ∧ H.Adj x z) := by
    rintro x y z ⟨hxy, hyz, hxz⟩
    have h_ne1 : x.1 ≠ y.1 := fun h => hxy.1 (Subtype.ext h)
    have h_ne2 : y.1 ≠ z.1 := fun h => hyz.1 (Subtype.ext h)
    have h_ne3 : x.1 ≠ z.1 := fun h => hxz.1 (Subtype.ext h)
    have hvx : v ≠ x.1 := fun h => (Finset.mem_sdiff.mp x.2).2 (h ▸ Finset.mem_insert_self v N)
    have hvy : v ≠ y.1 := fun h => (Finset.mem_sdiff.mp y.2).2 (h ▸ Finset.mem_insert_self v N)
    have hvz : v ≠ z.1 := fun h => (Finset.mem_sdiff.mp z.2).2 (h ▸ Finset.mem_insert_self v N)
    have hnvx : ¬ G.Adj v x.1 := fun h => (Finset.mem_sdiff.mp x.2).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v x.1).mpr h))
    have hnvy : ¬ G.Adj v y.1 := fun h => (Finset.mem_sdiff.mp y.2).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v y.1).mpr h))
    have hnvz : ¬ G.Adj v z.1 := fun h => (Finset.mem_sdiff.mp z.2).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v z.1).mpr h))
    have hQcard : ({v, x.1, y.1, z.1} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hvx, hvy, hvz]),
        Finset.card_insert_of_notMem (by simp [h_ne1, h_ne3]),
        Finset.card_pair h_ne2]
    obtain ⟨p, hp, q, hq, hadj⟩ := halpha {v, x.1, y.1, z.1} hQcard.ge
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact G.ne_of_adj hadj rfl
      | exact hnvx hadj | exact hnvx ((G.adj_comm _ _).mp hadj)
      | exact hnvy hadj | exact hnvy ((G.adj_comm _ _).mp hadj)
      | exact hnvz hadj | exact hnvz ((G.adj_comm _ _).mp hadj)
      | exact hxy.2 hadj | exact hxy.2 ((G.adj_comm _ _).mp hadj)
      | exact hyz.2 hadj | exact hyz.2 ((G.adj_comm _ _).mp hadj)
      | exact hxz.2 hadj | exact hxz.2 ((G.adj_comm _ _).mp hadj)
  have hH_deg_le : ∀ x : M, H.degree x ≤ 3 := by
    intro x
    by_contra hlt3
    have h4 : 4 ≤ (H.neighborFinset x).card := by change 4 ≤ H.degree x at *; omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h4
    have hS'card : (S.image Subtype.val).card = 4 := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hScard]
    obtain ⟨p, hp, q, hq, hpq, hnot⟩ := hk4 (S.image Subtype.val) hS'card.ge
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
    have hxp' : H.Adj x p' := (H.mem_neighborFinset x p').mp (hSsub hp')
    have hxq' : H.Adj x q' := (H.mem_neighborFinset x q').mp (hSsub hq')
    have hp'q' : p' ≠ q' := fun h => hpq (congrArg Subtype.val h)
    exact hH_trifree x p' q' ⟨hxp', ⟨hp'q', hnot⟩, hxq'⟩
  have h_u_M : ∀ u ∈ N, (G.neighborFinset u ∩ M).card = 2 := by
    intro u hu
    have h_sub : G.neighborFinset u ⊆ insert v M := by
      intro z hz
      have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz
      by_cases hzv : z = v
      · rw [hzv]; exact Finset.mem_insert_self v M
      · apply Finset.mem_insert_of_mem
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨hzv, fun hzN => h_edge_N u hu z hzN (G.ne_of_adj huz) huz⟩
    have hv_in : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr ((G.adj_comm _ _).mp ((G.mem_neighborFinset v u).mp hu))
    have hv_notM : v ∉ M := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v N)
    have h_eq : G.neighborFinset u \ {v} = G.neighborFinset u ∩ M := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_inter]
      constructor
      · rintro ⟨hz, hzv⟩
        rcases Finset.mem_insert.mp (h_sub hz) with rfl | hzM
        · exact absurd rfl hzv
        · exact ⟨hz, hzM⟩
      · rintro ⟨hz, hzM⟩
        exact ⟨hz, fun h => hv_notM (h ▸ hzM)⟩
    have h_add := card_sdiff_add (Finset.singleton_subset_iff.mpr hv_in)
    rw [h_eq, Finset.card_singleton] at h_add
    have hdegu : (G.neighborFinset u).card = 3 := hreg u
    omega
  have h_x_deg : ∀ x : M, H.degree x = 2 + (G.neighborFinset x.1 ∩ N).card := by
    intro x
    have h_sub : G.neighborFinset x.1 ⊆ N ∪ M := by
      intro z hz
      have hxz : G.Adj x.1 z := (G.mem_neighborFinset x.1 z).mp hz
      by_cases hzM : z ∈ M
      · exact Finset.mem_union_right _ hzM
      · apply Finset.mem_union_left
        have hz_ins : z ∈ insert v N := by
          by_contra hni; exact hzM (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hni⟩)
        rcases Finset.mem_insert.mp hz_ins with hzv | hzN
        · rw [hzv] at hxz; exfalso; exact (Finset.mem_sdiff.mp x.2).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v x.1).mpr ((G.adj_comm _ _).mp hxz)))
        · exact hzN
    have hdisj : Disjoint (G.neighborFinset x.1 ∩ N) (G.neighborFinset x.1 ∩ M) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp hz1).2)
    have hunion : G.neighborFinset x.1 = (G.neighborFinset x.1 ∩ N) ∪ (G.neighborFinset x.1 ∩ M) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hz; rcases Finset.mem_union.mp (h_sub hz) with hzN | hzM
        · exact Or.inl ⟨hz, hzN⟩
        · exact Or.inr ⟨hz, hzM⟩
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hcard_G : 3 = (G.neighborFinset x.1 ∩ N).card + (G.neighborFinset x.1 ∩ M).card := by
      have h1 := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj] at h1
      have hdegx : (G.neighborFinset x.1).card = 3 := hreg x.1
      omega
    have h_part_M : (G.neighborFinset x.1 ∩ M).card + H.degree x = 5 := by
      let G_M : Finset M := Finset.univ.filter (fun y : M => G.Adj x.1 y.1)
      have hG_M_card : G_M.card = (G.neighborFinset x.1 ∩ M).card := by
        refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy
          simp only [G_M, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr hy, y.2⟩
        · intro y₁ _ y₂ _ h; exact Subtype.ext h
        · intro z hz
          obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
          exact ⟨⟨z, hz2⟩, by simp [G_M, (G.mem_neighborFinset x.1 z).mp hz1], rfl⟩
      have hunion_M : Finset.univ.erase x = G_M ∪ H.neighborFinset x := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          G_M, Finset.mem_filter, true_and, H.mem_neighborFinset, H]
        constructor
        · intro hyx
          by_cases hadj : G.Adj x.1 y.1
          · exact Or.inl hadj
          · exact Or.inr ⟨hyx.symm, hadj⟩
        · rintro (hadj | ⟨hxy, _⟩)
          · exact fun h => G.ne_of_adj (h ▸ hadj) rfl
          · exact hxy.symm
      have hdisj_M : Disjoint G_M (H.neighborFinset x) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        simp only [G_M, Finset.mem_filter, Finset.mem_univ, true_and] at hy1
        exact ((H.mem_neighborFinset x y).mp hy2).2 hy1
      have h1 := congrArg Finset.card hunion_M
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_coe,
        hMcard, Finset.card_union_of_disjoint hdisj_M, hG_M_card] at h1
      change (G.neighborFinset x.1 ∩ M).card + (H.neighborFinset x).card = 5
      omega
    omega
  have h_sum_N_M : ∑ x : M, (G.neighborFinset x.1 ∩ N).card = 6 := by
    calc ∑ x : M, (G.neighborFinset x.1 ∩ N).card
        = ∑ x ∈ M, (G.neighborFinset x ∩ N).card := by
          refine Finset.sum_bij (fun x _ => x.1) (fun x _ => x.2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun z hz => ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      _ = ∑ u ∈ N, (G.neighborFinset u ∩ M).card := sum_card_inter_comm G M N
      _ = ∑ _u ∈ N, 2 := Finset.sum_congr rfl fun u hu => h_u_M u hu
      _ = 6 := by simp [hNcard]
  have h_sum_H : ∑ x : M, H.degree x = 18 := by
    have h1 : ∑ x : M, H.degree x = ∑ x : M, (2 + (G.neighborFinset x.1 ∩ N).card) :=
      Finset.sum_congr rfl fun x _ => h_x_deg x
    rw [h1, Finset.sum_add_distrib, h_sum_N_M]
    simp [Fintype.card_coe, hMcard]
  have h_H_deg3 : ∀ x : M, H.degree x = 3 := by
    intro x
    by_contra hne
    have hlt : H.degree x < 3 := lt_of_le_of_ne (hH_deg_le x) hne
    have h_rest : ∑ y ∈ Finset.univ.erase x, H.degree y ≤ 15 := by
      calc ∑ y ∈ Finset.univ.erase x, H.degree y
          ≤ ∑ _y ∈ Finset.univ.erase x, 3 := Finset.sum_le_sum fun y _ => hH_deg_le y
        _ = 15 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
            Finset.card_univ, Fintype.card_coe, hMcard]
          norm_num
    have h_split := Finset.add_sum_erase Finset.univ (fun y : M => H.degree y) (Finset.mem_univ x)
    omega
  have h_x_N1 : ∀ x : M, (G.neighborFinset x.1 ∩ N).card = 1 := by
    intro x
    have h1 := h_x_deg x
    have h2 := h_H_deg3 x
    omega
  obtain ⟨w₁⟩ := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe, hMcard]; omega : 0 < Fintype.card M)
  let B : Finset M := H.neighborFinset w₁
  let A : Finset M := Finset.univ \ B
  have hBcard : B.card = 3 := h_H_deg3 w₁
  have hAcard : A.card = 3 := by
    have := card_sdiff_add (Finset.subset_univ B)
    rw [Finset.card_univ, Fintype.card_coe, hMcard, hBcard] at this
    change (Finset.univ \ B).card = 3
    omega
  have h_B_no_edge : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ¬ H.Adj b₁ b₂ :=
    fun b₁ hb₁ b₂ hb₂ hadj => hH_trifree w₁ b₁ b₂
      ⟨(H.mem_neighborFinset w₁ b₁).mp hb₁, hadj, (H.mem_neighborFinset w₁ b₂).mp hb₂⟩
  have h_BA_all : ∀ b ∈ B, ∀ a ∈ A, H.Adj b a := by
    intro b hb a ha
    have hsub : H.neighborFinset b ⊆ A := by
      intro z hz
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzB => ?_⟩
      exact h_B_no_edge b hb z hzB ((H.mem_neighborFinset b z).mp hz)
    have heq : H.neighborFinset b = A :=
      Finset.eq_of_subset_of_card_le hsub (by have := h_H_deg3 b; change (H.neighborFinset b).card = 3 at this; omega)
    rw [← H.mem_neighborFinset, heq]
    exact ha
  let A' : Finset V := A.image Subtype.val
  let B' : Finset V := B.image Subtype.val
  have hA'card : A'.card = 3 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hAcard]
  have hB'card : B'.card = 3 := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hBcard]
  have hA'sub : A' ⊆ M := by
    intro z hz; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz; exact a.2
  have hB'sub : B' ⊆ M := by
    intro z hz; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz; exact b.2
  have hA'B'_disj : Disjoint A' B' := by
    rw [Finset.disjoint_left]; intro z hzA hzB
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hzA
    obtain ⟨b, hbB, hba⟩ := Finset.mem_image.mp hzB
    have ha_eq_b : a = b := Subtype.ext hba.symm
    rw [ha_eq_b] at haA
    exact (Finset.mem_sdiff.mp haA).2 hbB
  have hA'B'_union : A' ∪ B' = M := by
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset hA'sub hB'sub) ?_
    rw [Finset.card_union_of_disjoint hA'B'_disj, hA'card, hB'card, hMcard]
  have h_no_AB : ∀ a ∈ A', ∀ b ∈ B', ¬ G.Adj a b := by
    intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    exact fun hadj => (h_BA_all b' hb' a' ha').2 ((G.adj_comm _ _).mp hadj)
  have h_u_AB : ∀ u ∈ N, (G.neighborFinset u ∩ A').card + (G.neighborFinset u ∩ B').card = 2 := by
    intro u hu
    have h_int : G.neighborFinset u ∩ M = (G.neighborFinset u ∩ A') ∪ (G.neighborFinset u ∩ B') := by
      rw [← hA'B'_union, Finset.inter_union_distrib_left]
    have h_disj : Disjoint (G.neighborFinset u ∩ A') (G.neighborFinset u ∩ B') :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hA'B'_disj)
    have h1 := congrArg Finset.card h_int
    rw [Finset.card_union_of_disjoint h_disj, h_u_M u hu] at h1
    exact h1.symm
  have h_sum_A' : ∑ u ∈ N, (G.neighborFinset u ∩ A').card = 3 := by
    rw [sum_card_inter_comm G N A']
    calc ∑ a ∈ A', (G.neighborFinset a ∩ N).card
        = ∑ a ∈ A', 1 := Finset.sum_congr rfl fun a ha => h_x_N1 ⟨a, hA'sub ha⟩
      _ = 3 := by simp [hA'card]
  have h_choose_u : ∃ u₁ ∈ N, ∃ u₂ ∈ N, u₁ ≠ u₂ ∧
      (G.neighborFinset u₁ ∩ A').card + (G.neighborFinset u₂ ∩ A').card ≤ 2 ∧
      (G.neighborFinset u₁ ∩ B').card + (G.neighborFinset u₂ ∩ B').card ≤ 2 := by
    by_cases hall1 : ∀ u ∈ N, (G.neighborFinset u ∩ A').card = 1
    · obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < N.card)
      have h1 := hall1 u₁ hu₁
      have h2 := hall1 u₂ hu₂
      have hb1 := h_u_AB u₁ hu₁
      have hb2 := h_u_AB u₂ hu₂
      exact ⟨u₁, hu₁, u₂, hu₂, hne, by omega, by omega⟩
    · push_neg at hall1
      obtain ⟨u₁, hu₁, hne1⟩ := hall1
      have hle2 : (G.neighborFinset u₁ ∩ A').card ≤ 2 := by have := h_u_AB u₁ hu₁; omega
      have h_er_sum : ∑ u ∈ N.erase u₁, (G.neighborFinset u ∩ A').card +
          (G.neighborFinset u₁ ∩ A').card = 3 := by
        rw [add_comm, Finset.add_sum_erase N (fun u => (G.neighborFinset u ∩ A').card) hu₁]
        exact h_sum_A'
      have h_er_card : (N.erase u₁).card = 2 := by rw [Finset.card_erase_of_mem hu₁, hNcard]
      rcases Nat.lt_or_gt_of_ne hne1 with h0 | h2
      · have hc0 : (G.neighborFinset u₁ ∩ A').card = 0 := by omega
        have h_er2 : ∑ u ∈ N.erase u₁, (G.neighborFinset u ∩ A').card = 3 := by omega
        have h_ex : ∃ u₂ ∈ N.erase u₁, 2 ≤ (G.neighborFinset u₂ ∩ A').card := by
          by_contra h_all
          push_neg at h_all
          have hle : ∑ u ∈ N.erase u₁, (G.neighborFinset u ∩ A').card ≤
              ∑ _u ∈ N.erase u₁, 1 := Finset.sum_le_sum fun u hu => by have := h_all u hu; omega
          simp [h_er_card] at hle
          omega
        obtain ⟨u₂, hu₂_er, hu₂_ge⟩ := h_ex
        have hu₂ : u₂ ∈ N := Finset.mem_of_mem_erase hu₂_er
        have h12 : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₂_er).1.symm
        have h_ab1 := h_u_AB u₁ hu₁
        have h_ab2 := h_u_AB u₂ hu₂
        exact ⟨u₁, hu₁, u₂, hu₂, h12, by omega, by omega⟩
      · have hc2 : (G.neighborFinset u₁ ∩ A').card = 2 := by omega
        have h_er1 : ∑ u ∈ N.erase u₁, (G.neighborFinset u ∩ A').card = 1 := by omega
        have h_ex : ∃ u₂ ∈ N.erase u₁, (G.neighborFinset u₂ ∩ A').card = 0 := by
          by_contra h_all
          push_neg at h_all
          have hge : ∑ _u ∈ N.erase u₁, 1 ≤
              ∑ u ∈ N.erase u₁, (G.neighborFinset u ∩ A').card :=
            Finset.sum_le_sum fun u hu => Nat.pos_of_ne_zero (h_all u hu)
          simp [h_er_card] at hge
          omega
        obtain ⟨u₂, hu₂_er, hc0⟩ := h_ex
        have hu₂ : u₂ ∈ N := Finset.mem_of_mem_erase hu₂_er
        have h12 : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₂_er).1.symm
        have h_ab1 := h_u_AB u₁ hu₁
        have h_ab2 := h_u_AB u₂ hu₂
        exact ⟨u₁, hu₁, u₂, hu₂, h12, by omega, by omega⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, h12, hsumA, hsumB⟩ := h_choose_u
  have hA_rem : 0 < (A' \ ((G.neighborFinset u₁ ∩ A') ∪ (G.neighborFinset u₂ ∩ A'))).card := by
    have h1 := card_sdiff_ge A' ((G.neighborFinset u₁ ∩ A') ∪ (G.neighborFinset u₂ ∩ A'))
    have h2 := Finset.card_union_le (G.neighborFinset u₁ ∩ A') (G.neighborFinset u₂ ∩ A')
    omega
  have hB_rem : 0 < (B' \ ((G.neighborFinset u₁ ∩ B') ∪ (G.neighborFinset u₂ ∩ B'))).card := by
    have h1 := card_sdiff_ge B' ((G.neighborFinset u₁ ∩ B') ∪ (G.neighborFinset u₂ ∩ B'))
    have h2 := Finset.card_union_le (G.neighborFinset u₁ ∩ B') (G.neighborFinset u₂ ∩ B')
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hA_rem
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hB_rem
  have haA' : a ∈ A' := (Finset.mem_sdiff.mp ha).1
  have hbB' : b ∈ B' := (Finset.mem_sdiff.mp hb).1
  have haM : a ∈ M := hA'sub haA'
  have hbM : b ∈ M := hB'sub hbB'
  have hna12 : ¬ G.Adj u₁ u₂ := h_edge_N u₁ hu₁ u₂ hu₂ h12
  have hnu1a : ¬ G.Adj u₁ a := fun h => (Finset.mem_sdiff.mp ha).2
    (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ a).mpr h, haA'⟩))
  have hnu2a : ¬ G.Adj u₂ a := fun h => (Finset.mem_sdiff.mp ha).2
    (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ a).mpr h, haA'⟩))
  have hnu1b : ¬ G.Adj u₁ b := fun h => (Finset.mem_sdiff.mp hb).2
    (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ b).mpr h, hbB'⟩))
  have hnu2b : ¬ G.Adj u₂ b := fun h => (Finset.mem_sdiff.mp hb).2
    (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ b).mpr h, hbB'⟩))
  have hnab : ¬ G.Adj a b := h_no_AB a haA' b hbB'
  have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hA'B'_disj haA' (h ▸ hbB')
  have hau1 : a ≠ u₁ := fun h => (Finset.mem_sdiff.mp haM).2 (Finset.mem_insert_of_mem (h ▸ hu₁))
  have hau2 : a ≠ u₂ := fun h => (Finset.mem_sdiff.mp haM).2 (Finset.mem_insert_of_mem (h ▸ hu₂))
  have hbu1 : b ≠ u₁ := fun h => (Finset.mem_sdiff.mp hbM).2 (Finset.mem_insert_of_mem (h ▸ hu₁))
  have hbu2 : b ≠ u₂ := fun h => (Finset.mem_sdiff.mp hbM).2 (Finset.mem_insert_of_mem (h ▸ hu₂))
  have hQcard : ({u₁, u₂, a, b} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, hau1.symm, hbu1.symm]),
      Finset.card_insert_of_notMem (by simp [hau2.symm, hbu2.symm]),
      Finset.card_pair hab_ne]
  obtain ⟨p, hp, q, hq, hadj⟩ := halpha {u₁, u₂, a, b} hQcard.ge
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
  all_goals first
    | exact G.ne_of_adj hadj rfl
    | exact hna12 hadj | exact hna12 ((G.adj_comm _ _).mp hadj)
    | exact hnu1a hadj | exact hnu1a ((G.adj_comm _ _).mp hadj)
    | exact hnu2a hadj | exact hnu2a ((G.adj_comm _ _).mp hadj)
    | exact hnu1b hadj | exact hnu1b ((G.adj_comm _ _).mp hadj)
    | exact hnu2b hadj | exact hnu2b ((G.adj_comm _ _).mp hadj)
    | exact hnab hadj | exact hnab ((G.adj_comm _ _).mp hadj)

private lemma no_regular3_k4free_alpha3 {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 10) (G : SimpleGraph V)
    (hreg : ∀ v, G.degree v = 3)
    (hk4 : ∀ S : Finset V, 4 ≤ S.card → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v)
    (halpha : ∀ S : Finset V, 4 ≤ S.card → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v) :
    False := by
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hneV
  let N := G.neighborFinset v
  have hNcard : N.card = 3 := hreg v
  have hv_not_N : v ∉ N := G.notMem_neighborFinset_self v
  let M : Finset V := Finset.univ \ insert v N
  have h_ins_sub : insert v N ⊆ Finset.univ := Finset.subset_univ _
  have hMcard : M.card = 6 := by
    have h1 := card_sdiff_add h_ins_sub
    rw [Finset.card_insert_of_notMem hv_not_N, hNcard, Finset.card_univ, hV] at h1
    change (Finset.univ \ insert v N).card = 6
    omega
  have h_not_k4_set : ∀ S : Finset V, (∀ u ∈ S, ∀ w ∈ S, u ≠ w → G.Adj u w) → S.card ≤ 3 := by
    intro S hcl
    by_contra h4
    obtain ⟨u, hu, w, hw, hne, hnot⟩ := hk4 S (by omega)
    exact hnot (hcl u hu w hw hne)
  have h_pair_N_clique : ∀ u₁ ∈ N, ∀ u₂ ∈ N, u₁ ≠ u₂ → ¬ G.Adj u₁ u₂ →
      (∀ x ∈ M \ (G.neighborFinset u₁ ∪ G.neighborFinset u₂),
       ∀ y ∈ M \ (G.neighborFinset u₁ ∪ G.neighborFinset u₂),
       x ≠ y → G.Adj x y) ∧
      (M \ (G.neighborFinset u₁ ∪ G.neighborFinset u₂)).card ≤ 3 := by
    intro u₁ hu₁ u₂ hu₂ h12 hna
    let T := M \ (G.neighborFinset u₁ ∪ G.neighborFinset u₂)
    have hcl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      by_contra hna_xy
      have hxM : x ∈ M := (Finset.mem_sdiff.mp hx).1
      have hyM : y ∈ M := (Finset.mem_sdiff.mp hy).1
      have hx_not_N : x ∉ insert v N := (Finset.mem_sdiff.mp hxM).2
      have hy_not_N : y ∉ insert v N := (Finset.mem_sdiff.mp hyM).2
      have hxu₁ : x ≠ u₁ := fun h => hx_not_N (Finset.mem_insert_of_mem (h ▸ hu₁))
      have hxu₂ : x ≠ u₂ := fun h => hx_not_N (Finset.mem_insert_of_mem (h ▸ hu₂))
      have hyu₁ : y ≠ u₁ := fun h => hy_not_N (Finset.mem_insert_of_mem (h ▸ hu₁))
      have hyu₂ : y ≠ u₂ := fun h => hy_not_N (Finset.mem_insert_of_mem (h ▸ hu₂))
      have hnu₁x : ¬ G.Adj u₁ x := fun h =>
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ ((G.mem_neighborFinset u₁ x).mpr h))
      have hnu₂x : ¬ G.Adj u₂ x := fun h =>
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ ((G.mem_neighborFinset u₂ x).mpr h))
      have hnu₁y : ¬ G.Adj u₁ y := fun h =>
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ ((G.mem_neighborFinset u₁ y).mpr h))
      have hnu₂y : ¬ G.Adj u₂ y := fun h =>
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _ ((G.mem_neighborFinset u₂ y).mpr h))
      have hQcard : ({u₁, u₂, x, y} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, hxu₁.symm, hyu₁.symm]),
          Finset.card_insert_of_notMem (by simp [hxu₂.symm, hyu₂.symm]),
          Finset.card_pair hxy]
      obtain ⟨p, hp, q, hq, hadj⟩ := halpha {u₁, u₂, x, y} hQcard.ge
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
      all_goals first
        | exact G.ne_of_adj hadj rfl
        | exact hna hadj
        | exact hna ((G.adj_comm _ _).mp hadj)
        | exact hnu₁x hadj
        | exact hnu₁x ((G.adj_comm _ _).mp hadj)
        | exact hnu₁y hadj
        | exact hnu₁y ((G.adj_comm _ _).mp hadj)
        | exact hnu₂x hadj
        | exact hnu₂x ((G.adj_comm _ _).mp hadj)
        | exact hnu₂y hadj
        | exact hnu₂y ((G.adj_comm _ _).mp hadj)
        | exact hna_xy hadj
        | exact hna_xy ((G.adj_comm _ _).mp hadj)
    exact ⟨hcl, h_not_k4_set T hcl⟩
  by_cases h_edge_N : ∃ u₁ ∈ N, ∃ u₂ ∈ N, u₁ ≠ u₂ ∧ G.Adj u₁ u₂
  · obtain ⟨u₁, hu₁, u₂, hu₂, h12, h_adj12⟩ := h_edge_N
    have hu₂_er : u₂ ∈ N.erase u₁ := Finset.mem_erase.mpr ⟨h12.symm, hu₂⟩
    have h_er_card : ((N.erase u₁).erase u₂).card = 1 := by
      rw [Finset.card_erase_of_mem hu₂_er, Finset.card_erase_of_mem hu₁, hNcard]
    obtain ⟨u₃, hu₃_eq⟩ := Finset.card_eq_one.mp h_er_card
    have hu₃_mem : u₃ ∈ (N.erase u₁).erase u₂ := by rw [hu₃_eq]; exact Finset.mem_singleton_self u₃
    have hu₃ : u₃ ∈ N := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₃_mem)
    have h23 : u₂ ≠ u₃ := (Finset.mem_erase.mp hu₃_mem).1.symm
    have h13 : u₁ ≠ u₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu₃_mem)).1.symm
    have hv1 : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp hu₁
    have hv2 : G.Adj v u₂ := (G.mem_neighborFinset v u₂).mp hu₂
    have hv3 : G.Adj v u₃ := (G.mem_neighborFinset v u₃).mp hu₃
    have hv_ne1 : v ≠ u₁ := G.ne_of_adj hv1
    have hv_ne2 : v ≠ u₂ := G.ne_of_adj hv2
    have hv_ne3 : v ≠ u₃ := G.ne_of_adj hv3
    by_cases h_two : G.Adj u₁ u₃ ∨ G.Adj u₂ u₃
    · rcases h_two with h13_adj | h23_adj
      · have h_not23 : ¬ G.Adj u₂ u₃ := by
          intro h23_adj
          have hQcard : ({v, u₁, u₂, u₃} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hv_ne1, hv_ne2, hv_ne3]),
              Finset.card_insert_of_notMem (by simp [h12, h13]),
              Finset.card_pair h23]
          obtain ⟨p, hp, q, hq, hpq, hnot⟩ := hk4 {v, u₁, u₂, u₃} hQcard.ge
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
          all_goals first
            | exact absurd rfl hpq
            | exact hnot hv1 | exact hnot ((G.adj_comm _ _).mp hv1)
            | exact hnot hv2 | exact hnot ((G.adj_comm _ _).mp hv2)
            | exact hnot hv3 | exact hnot ((G.adj_comm _ _).mp hv3)
            | exact hnot h_adj12 | exact hnot ((G.adj_comm _ _).mp h_adj12)
            | exact hnot h13_adj | exact hnot ((G.adj_comm _ _).mp h13_adj)
            | exact hnot h23_adj | exact hnot ((G.adj_comm _ _).mp h23_adj)
        have h_u2_M : (G.neighborFinset u₂ ∩ M).card ≤ 1 := by
          have hsub : {v, u₁} ⊆ G.neighborFinset u₂ \ M := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz <;> rw [hz]
            · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₂ v).mpr ((G.adj_comm _ _).mp hv2),
                fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v N)⟩
            · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₂ u₁).mpr ((G.adj_comm _ _).mp h_adj12),
                fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hu₁)⟩
          have h_card2 : 2 ≤ (G.neighborFinset u₂ \ M).card := by
            rw [← Finset.card_pair hv_ne1]; exact Finset.card_le_card hsub
          have h_sdiff := card_sdiff_ge (G.neighborFinset u₂) (G.neighborFinset u₂ ∩ M)
          have h_eq : G.neighborFinset u₂ \ (G.neighborFinset u₂ ∩ M) = G.neighborFinset u₂ \ M := by
            ext z; simp [Finset.mem_sdiff, Finset.mem_inter]
          have h_add := card_sdiff_add (Finset.inter_subset_left : G.neighborFinset u₂ ∩ M ⊆ G.neighborFinset u₂)
          rw [h_eq] at h_add
          have hdeg2 : (G.neighborFinset u₂).card = 3 := hreg u₂
          omega
        have h_u3_M : (G.neighborFinset u₃ ∩ M).card ≤ 1 := by
          have hsub : {v, u₁} ⊆ G.neighborFinset u₃ \ M := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz <;> rw [hz]
            · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₃ v).mpr ((G.adj_comm _ _).mp hv3),
                fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v N)⟩
            · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₃ u₁).mpr ((G.adj_comm _ _).mp h13_adj),
                fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hu₁)⟩
          have h_card2 : 2 ≤ (G.neighborFinset u₃ \ M).card := by
            rw [← Finset.card_pair hv_ne1]; exact Finset.card_le_card hsub
          have h_eq : G.neighborFinset u₃ \ (G.neighborFinset u₃ ∩ M) = G.neighborFinset u₃ \ M := by
            ext z; simp [Finset.mem_sdiff, Finset.mem_inter]
          have h_add := card_sdiff_add (Finset.inter_subset_left : G.neighborFinset u₃ ∩ M ⊆ G.neighborFinset u₃)
          rw [h_eq] at h_add
          have hdeg3 : (G.neighborFinset u₃).card = 3 := hreg u₃
          omega
        have h_eq_T : M \ (G.neighborFinset u₂ ∪ G.neighborFinset u₃) =
            M \ (G.neighborFinset u₂ ∩ M ∪ G.neighborFinset u₃ ∩ M) := by
          ext z; simp [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
        have hT4 : 4 ≤ (M \ (G.neighborFinset u₂ ∪ G.neighborFinset u₃)).card := by
          rw [h_eq_T]
          have h1 := card_sdiff_ge M (G.neighborFinset u₂ ∩ M ∪ G.neighborFinset u₃ ∩ M)
          have h2 := Finset.card_union_le (G.neighborFinset u₂ ∩ M) (G.neighborFinset u₃ ∩ M)
          omega
        have hT3 := (h_pair_N_clique u₂ hu₂ u₃ hu₃ h23 h_not23).2
        omega
      · have h_not13 : ¬ G.Adj u₁ u₃ := by
          intro h13_adj
          have hQcard : ({v, u₁, u₂, u₃} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hv_ne1, hv_ne2, hv_ne3]),
              Finset.card_insert_of_notMem (by simp [h12, h13]),
              Finset.card_pair h23]
          obtain ⟨p, hp, q, hq, hpq, hnot⟩ := hk4 {v, u₁, u₂, u₃} hQcard.ge
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
          all_goals first
            | exact absurd rfl hpq
            | exact hnot hv1 | exact hnot ((G.adj_comm _ _).mp hv1)
            | exact hnot hv2 | exact hnot ((G.adj_comm _ _).mp hv2)
            | exact hnot hv3 | exact hnot ((G.adj_comm _ _).mp hv3)
            | exact hnot h_adj12 | exact hnot ((G.adj_comm _ _).mp h_adj12)
            | exact hnot h13_adj | exact hnot ((G.adj_comm _ _).mp h13_adj)
            | exact hnot h23_adj | exact hnot ((G.adj_comm _ _).mp h23_adj)
        have h_u1_M : (G.neighborFinset u₁ ∩ M).card ≤ 1 := by
          have hsub : {v, u₂} ⊆ G.neighborFinset u₁ \ M := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz <;> rw [hz]
            · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₁ v).mpr ((G.adj_comm _ _).mp hv1),
                fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v N)⟩
            · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₁ u₂).mpr h_adj12,
                fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hu₂)⟩
          have h_card2 : 2 ≤ (G.neighborFinset u₁ \ M).card := by
            rw [← Finset.card_pair hv_ne2]; exact Finset.card_le_card hsub
          have h_eq : G.neighborFinset u₁ \ (G.neighborFinset u₁ ∩ M) = G.neighborFinset u₁ \ M := by
            ext z; simp [Finset.mem_sdiff, Finset.mem_inter]
          have h_add := card_sdiff_add (Finset.inter_subset_left : G.neighborFinset u₁ ∩ M ⊆ G.neighborFinset u₁)
          rw [h_eq] at h_add
          have hdeg1 : (G.neighborFinset u₁).card = 3 := hreg u₁
          omega
        have h_u3_M : (G.neighborFinset u₃ ∩ M).card ≤ 1 := by
          have hsub : {v, u₂} ⊆ G.neighborFinset u₃ \ M := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz <;> rw [hz]
            · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₃ v).mpr ((G.adj_comm _ _).mp hv3),
                fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v N)⟩
            · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₃ u₂).mpr ((G.adj_comm _ _).mp h23_adj),
                fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hu₂)⟩
          have h_card2 : 2 ≤ (G.neighborFinset u₃ \ M).card := by
            rw [← Finset.card_pair hv_ne2]; exact Finset.card_le_card hsub
          have h_eq : G.neighborFinset u₃ \ (G.neighborFinset u₃ ∩ M) = G.neighborFinset u₃ \ M := by
            ext z; simp [Finset.mem_sdiff, Finset.mem_inter]
          have h_add := card_sdiff_add (Finset.inter_subset_left : G.neighborFinset u₃ ∩ M ⊆ G.neighborFinset u₃)
          rw [h_eq] at h_add
          have hdeg3 : (G.neighborFinset u₃).card = 3 := hreg u₃
          omega
        have h_eq_T : M \ (G.neighborFinset u₁ ∪ G.neighborFinset u₃) =
            M \ (G.neighborFinset u₁ ∩ M ∪ G.neighborFinset u₃ ∩ M) := by
          ext z; simp [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
        have hT4 : 4 ≤ (M \ (G.neighborFinset u₁ ∪ G.neighborFinset u₃)).card := by
          rw [h_eq_T]
          have h1 := card_sdiff_ge M (G.neighborFinset u₁ ∩ M ∪ G.neighborFinset u₃ ∩ M)
          have h2 := Finset.card_union_le (G.neighborFinset u₁ ∩ M) (G.neighborFinset u₃ ∩ M)
          omega
        have hT3 := (h_pair_N_clique u₁ hu₁ u₃ hu₃ h13 h_not13).2
        omega
    · push_neg at h_two
      rcases h_two with ⟨h_not13, h_not23⟩
      have h_u3_M : (G.neighborFinset u₃ ∩ M).card ≤ 2 := by
        have hv_in : v ∈ G.neighborFinset u₃ \ M :=
          Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₃ v).mpr ((G.adj_comm _ _).mp hv3),
            fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v N)⟩
        have h1 := Finset.card_pos.mpr ⟨v, hv_in⟩
        have h_eq : G.neighborFinset u₃ \ (G.neighborFinset u₃ ∩ M) = G.neighborFinset u₃ \ M := by
          ext z; simp [Finset.mem_sdiff, Finset.mem_inter]
        have h_add := card_sdiff_add (Finset.inter_subset_left : G.neighborFinset u₃ ∩ M ⊆ G.neighborFinset u₃)
        rw [h_eq] at h_add
        have hdeg3 : (G.neighborFinset u₃).card = 3 := hreg u₃
        omega
      let M' := M \ G.neighborFinset u₃
      have hM'card_ge : 4 ≤ M'.card := by
        have h_eq : M \ (G.neighborFinset u₃ ∩ M) = M' := by
          ext z; simp [M', Finset.mem_sdiff, Finset.mem_inter]
        rw [← h_eq]
        have := card_sdiff_ge M (G.neighborFinset u₃ ∩ M)
        omega
      have h_u1_M' : (G.neighborFinset u₁ ∩ M').card ≤ 1 := by
        have hsub : {v, u₂} ⊆ G.neighborFinset u₁ \ M' := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> rw [hz]
          · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₁ v).mpr ((G.adj_comm _ _).mp hv1),
              fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (Finset.mem_insert_self v N)⟩
          · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₁ u₂).mpr h_adj12,
              fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (Finset.mem_insert_of_mem hu₂)⟩
        have h_card2 : 2 ≤ (G.neighborFinset u₁ \ M').card := by
          rw [← Finset.card_pair hv_ne2]; exact Finset.card_le_card hsub
        have h_eq : G.neighborFinset u₁ \ (G.neighborFinset u₁ ∩ M') = G.neighborFinset u₁ \ M' := by
          ext z; simp [Finset.mem_sdiff, Finset.mem_inter]
        have h_add := card_sdiff_add (Finset.inter_subset_left : G.neighborFinset u₁ ∩ M' ⊆ G.neighborFinset u₁)
        rw [h_eq] at h_add
        have hdeg1 : (G.neighborFinset u₁).card = 3 := hreg u₁
        omega
      have h_u2_M' : (G.neighborFinset u₂ ∩ M').card ≤ 1 := by
        have hsub : {v, u₁} ⊆ G.neighborFinset u₂ \ M' := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> rw [hz]
          · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₂ v).mpr ((G.adj_comm _ _).mp hv2),
              fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (Finset.mem_insert_self v N)⟩
          · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₂ u₁).mpr ((G.adj_comm _ _).mp h_adj12),
              fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (Finset.mem_insert_of_mem hu₁)⟩
        have h_card2 : 2 ≤ (G.neighborFinset u₂ \ M').card := by
          rw [← Finset.card_pair hv_ne1]; exact Finset.card_le_card hsub
        have h_eq : G.neighborFinset u₂ \ (G.neighborFinset u₂ ∩ M') = G.neighborFinset u₂ \ M' := by
          ext z; simp [Finset.mem_sdiff, Finset.mem_inter]
        have h_add := card_sdiff_add (Finset.inter_subset_left : G.neighborFinset u₂ ∩ M' ⊆ G.neighborFinset u₂)
        rw [h_eq] at h_add
        have hdeg2 : (G.neighborFinset u₂).card = 3 := hreg u₂
        omega
      let T₁ := M' \ G.neighborFinset u₁
      let T₂ := M' \ G.neighborFinset u₂
      have hT1_eq : T₁ = M \ (G.neighborFinset u₁ ∪ G.neighborFinset u₃) := by
        ext z; simp [T₁, M', Finset.mem_sdiff, Finset.mem_union]; tauto
      have hT2_eq : T₂ = M \ (G.neighborFinset u₂ ∪ G.neighborFinset u₃) := by
        ext z; simp [T₂, M', Finset.mem_sdiff, Finset.mem_union]; tauto
      have hT1_info := h_pair_N_clique u₁ hu₁ u₃ hu₃ h13 h_not13
      have hT2_info := h_pair_N_clique u₂ hu₂ u₃ hu₃ h23 h_not23
      rw [← hT1_eq] at hT1_info
      rw [← hT2_eq] at hT2_info
      have hT1_ge : M'.card - 1 ≤ T₁.card := by
        have h_eq : M' \ (G.neighborFinset u₁ ∩ M') = T₁ := by
          ext z; simp [T₁, Finset.mem_sdiff, Finset.mem_inter]
        rw [← h_eq]
        have := card_sdiff_ge M' (G.neighborFinset u₁ ∩ M')
        omega
      have hT2_ge : M'.card - 1 ≤ T₂.card := by
        have h_eq : M' \ (G.neighborFinset u₂ ∩ M') = T₂ := by
          ext z; simp [T₂, Finset.mem_sdiff, Finset.mem_inter]
        rw [← h_eq]
        have := card_sdiff_ge M' (G.neighborFinset u₂ ∩ M')
        omega
      have hM'4 : M'.card = 4 := by omega
      have hT1_3 : T₁.card = 3 := by omega
      have hT2_3 : T₂.card = 3 := by omega
      have h_inter1 : (G.neighborFinset u₁ ∩ M').card = 1 := by
        have h_add' := card_sdiff_add (Finset.inter_subset_right : G.neighborFinset u₁ ∩ M' ⊆ M')
        have h_eq : M' \ (G.neighborFinset u₁ ∩ M') = T₁ := by
          ext z; simp [T₁, Finset.mem_sdiff, Finset.mem_inter]
        rw [h_eq] at h_add'
        omega
      have h_inter2 : (G.neighborFinset u₂ ∩ M').card = 1 := by
        have h_add' := card_sdiff_add (Finset.inter_subset_right : G.neighborFinset u₂ ∩ M' ⊆ M')
        have h_eq : M' \ (G.neighborFinset u₂ ∩ M') = T₂ := by
          ext z; simp [T₂, Finset.mem_sdiff, Finset.mem_inter]
        rw [h_eq] at h_add'
        omega
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h_inter1
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h_inter2
      have ha_mem : a ∈ G.neighborFinset u₁ ∩ M' := by rw [ha_eq]; exact Finset.mem_singleton_self a
      have hb_mem : b ∈ G.neighborFinset u₂ ∩ M' := by rw [hb_eq]; exact Finset.mem_singleton_self b
      have haM' : a ∈ M' := (Finset.mem_inter.mp ha_mem).2
      have hbM' : b ∈ M' := (Finset.mem_inter.mp hb_mem).2
      have ha_adj : G.Adj u₁ a := (G.mem_neighborFinset u₁ a).mp (Finset.mem_inter.mp ha_mem).1
      have hb_adj : G.Adj u₂ b := (G.mem_neighborFinset u₂ b).mp (Finset.mem_inter.mp hb_mem).1
      have hT1_er : T₁ = M'.erase a := by
        ext z
        simp only [T₁, Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨hzM', hz_not⟩
          refine ⟨fun h => hz_not ?_, hzM'⟩
          rw [h]; exact (Finset.mem_inter.mp ha_mem).1
        · rintro ⟨hza, hzM'⟩
          refine ⟨hzM', fun hz_adj => hza ?_⟩
          have : z ∈ G.neighborFinset u₁ ∩ M' := Finset.mem_inter.mpr ⟨hz_adj, hzM'⟩
          rw [ha_eq, Finset.mem_singleton] at this
          exact this
      have hT2_er : T₂ = M'.erase b := by
        ext z
        simp only [T₂, Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨hzM', hz_not⟩
          refine ⟨fun h => hz_not ?_, hzM'⟩
          rw [h]; exact (Finset.mem_inter.mp hb_mem).1
        · rintro ⟨hzb, hzM'⟩
          refine ⟨hzM', fun hz_adj => hzb ?_⟩
          have : z ∈ G.neighborFinset u₂ ∩ M' := Finset.mem_inter.mpr ⟨hz_adj, hzM'⟩
          rw [hb_eq, Finset.mem_singleton] at this
          exact this
      by_cases hab : a = b
      · subst hab
        let C := M \ M'
        have hCcard : C.card = 2 := by
          have hM'sub : M' ⊆ M := Finset.sdiff_subset
          have := card_sdiff_add hM'sub
          dsimp [C]
          omega
        obtain ⟨c, d, hcd_ne, hC_eq⟩ := Finset.card_eq_two.mp hCcard
        have h_u3_C : ∀ z ∈ C, G.Adj u₃ z := by
          intro z hzC
          have hzM : z ∈ M := (Finset.mem_sdiff.mp hzC).1
          have hz_notM' : z ∉ M' := (Finset.mem_sdiff.mp hzC).2
          by_contra hna
          exact hz_notM' (Finset.mem_sdiff.mpr ⟨hzM, fun h => hna ((G.mem_neighborFinset u₃ z).mp h)⟩)
        have hc_adj3 : G.Adj u₃ c := h_u3_C c (by rw [hC_eq]; simp)
        have hd_adj3 : G.Adj u₃ d := h_u3_C d (by rw [hC_eq]; simp)
        have hcM : c ∈ M := (Finset.mem_sdiff.mp (by rw [hC_eq]; simp : c ∈ C)).1
        have hdM : d ∈ M := (Finset.mem_sdiff.mp (by rw [hC_eq]; simp : d ∈ C)).1
        have hc_notM' : c ∉ M' := (Finset.mem_sdiff.mp (by rw [hC_eq]; simp : c ∈ C)).2
        have hd_notM' : d ∉ M' := (Finset.mem_sdiff.mp (by rw [hC_eq]; simp : d ∈ C)).2
        have haM : a ∈ M := (Finset.mem_sdiff.mp haM').1
        have h_not_in_N : ∀ z ∈ M, z ≠ v ∧ z ≠ u₁ ∧ z ≠ u₂ ∧ z ≠ u₃ := by
          intro z hzM
          have hnot := (Finset.mem_sdiff.mp hzM).2
          simp only [Finset.mem_insert, not_or] at hnot
          exact ⟨hnot.1, fun h => hnot.2 (h ▸ hu₁), fun h => hnot.2 (h ▸ hu₂),
            fun h => hnot.2 (h ▸ hu₃)⟩
        have h_a_M : (G.neighborFinset a ∩ M).card ≤ 1 := by
          have hsub : {u₁, u₂} ⊆ G.neighborFinset a \ M := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz <;> rw [hz]
            · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a u₁).mpr ((G.adj_comm _ _).mp ha_adj),
                fun h => (h_not_in_N u₁ h).2.1 rfl⟩
            · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset a u₂).mpr ((G.adj_comm _ _).mp hb_adj),
                fun h => (h_not_in_N u₂ h).2.2.1 rfl⟩
          have h_card2 : 2 ≤ (G.neighborFinset a \ M).card := by
            rw [← Finset.card_pair h12]; exact Finset.card_le_card hsub
          have h_eq : G.neighborFinset a \ (G.neighborFinset a ∩ M) = G.neighborFinset a \ M := by
            ext z; simp [Finset.mem_sdiff, Finset.mem_inter]
          have h_add := card_sdiff_add (Finset.inter_subset_left : G.neighborFinset a ∩ M ⊆ G.neighborFinset a)
          rw [h_eq] at h_add
          have hdega : (G.neighborFinset a).card = 3 := hreg a
          omega
        have h_t_nbr : ∀ t ∈ T₁, ∃ z ∈ ({a, c, d} : Finset V), G.Adj t z := by
          intro t htT1
          have htM' : t ∈ M' := (Finset.mem_sdiff.mp htT1).1
          have htM : t ∈ M := (Finset.mem_sdiff.mp htM').1
          have hta : t ≠ a := by rw [hT1_er] at htT1; exact (Finset.mem_erase.mp htT1).1
          have h_T1_sub : T₁.erase t ⊆ G.neighborFinset t := by
            intro z hz
            rw [G.mem_neighborFinset]
            exact hT1_info.1 t htT1 z (Finset.mem_of_mem_erase hz) (Finset.mem_erase.mp hz).1.symm
          have h_er_card2 : (T₁.erase t).card = 2 := by
            rw [Finset.card_erase_of_mem htT1, hT1_3]
          have h_deg_t : (G.neighborFinset t).card = 3 := hreg t
          have h_ex : ∃ z ∈ G.neighborFinset t, z ∉ T₁.erase t := by
            by_contra h_all
            push_neg at h_all
            have h_le : (G.neighborFinset t).card ≤ (T₁.erase t).card := Finset.card_le_card h_all
            omega
          obtain ⟨z, hz_adj, hz_not⟩ := h_ex
          have htz_adj : G.Adj t z := (G.mem_neighborFinset t z).mp hz_adj
          have hz_in_M : z ∈ M := by
            by_contra hz_notM
            have h_in_ins : z ∈ insert v N := by
              by_contra hni
              exact hz_notM (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hni⟩)
            rcases Finset.mem_insert.mp h_in_ins with hzv | hzN
            · rw [hzv] at htz_adj
              have hvt : G.Adj v t := (G.adj_comm _ _).mp htz_adj
              exact (Finset.mem_sdiff.mp htM).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v t).mpr hvt))
            · have : z = u₁ ∨ z = u₂ ∨ z = u₃ := by
                by_contra hne
                push_neg at hne
                have : z ∈ (N.erase u₁).erase u₂ :=
                  Finset.mem_erase.mpr ⟨hne.2.1, Finset.mem_erase.mpr ⟨hne.1, hzN⟩⟩
                rw [hu₃_eq, Finset.mem_singleton] at this
                exact hne.2.2 this
              rcases this with hzu | hzu | hzu
              · rw [hzu] at htz_adj
                exact (Finset.mem_sdiff.mp htT1).2 ((G.mem_neighborFinset u₁ t).mpr ((G.adj_comm _ _).mp htz_adj))
              · rw [hzu] at htz_adj
                rw [hT1_er, ← hT2_er] at htT1
                exact (Finset.mem_sdiff.mp htT1).2 ((G.mem_neighborFinset u₂ t).mpr ((G.adj_comm _ _).mp htz_adj))
              · rw [hzu] at htz_adj
                exact (Finset.mem_sdiff.mp htM').2 ((G.mem_neighborFinset u₃ t).mpr ((G.adj_comm _ _).mp htz_adj))
          have hz_mem_acd : z ∈ ({a, c, d} : Finset V) := by
            by_cases hzc : z ∈ C
            · rw [hC_eq] at hzc; simp only [Finset.mem_insert, Finset.mem_singleton] at hzc ⊢
              rcases hzc with hzc | hzc <;> simp [hzc]
            · have hzM' : z ∈ M' := Finset.mem_sdiff.mpr ⟨hz_in_M, fun h =>
                hzc (Finset.mem_sdiff.mpr ⟨hz_in_M, fun hm' => (Finset.mem_sdiff.mp hm').2 h⟩)⟩
              by_cases hza : z = a
              · simp [hza]
              · exfalso
                have hzT1 : z ∈ T₁ := by rw [hT1_er]; exact Finset.mem_erase.mpr ⟨hza, hzM'⟩
                have htz_ne : t ≠ z := G.ne_of_adj htz_adj
                exact hz_not (Finset.mem_erase.mpr ⟨htz_ne.symm, hzT1⟩)
          exact ⟨z, hz_mem_acd, htz_adj⟩
        have h_sum_t : 3 ≤ (G.neighborFinset a ∩ T₁).card + (G.neighborFinset c ∩ T₁).card +
            (G.neighborFinset d ∩ T₁).card := by
          have h_sub_union : T₁ ⊆ (G.neighborFinset a ∩ T₁) ∪ (G.neighborFinset c ∩ T₁) ∪
              (G.neighborFinset d ∩ T₁) := by
            intro t ht
            obtain ⟨z, hz_acd, htz⟩ := h_t_nbr t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_acd
            rcases hz_acd with hza | hzc | hzd
            · rw [hza] at htz
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a t).mpr ((G.adj_comm _ _).mp htz), ht⟩))
            · rw [hzc] at htz
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c t).mpr ((G.adj_comm _ _).mp htz), ht⟩))
            · rw [hzd] at htz
              exact Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset d t).mpr ((G.adj_comm _ _).mp htz), ht⟩)
          have h1 := Finset.card_le_card h_sub_union
          have h2 := Finset.card_union_le (G.neighborFinset a ∩ T₁ ∪ G.neighborFinset c ∩ T₁) (G.neighborFinset d ∩ T₁)
          have h3 := Finset.card_union_le (G.neighborFinset a ∩ T₁) (G.neighborFinset c ∩ T₁)
          omega
        have h_a_T1 : (G.neighborFinset a ∩ T₁).card ≤ 1 := by
          have : G.neighborFinset a ∩ T₁ ⊆ G.neighborFinset a ∩ M := by
            intro z hz
            have hzT1 := (Finset.mem_inter.mp hz).2
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzT1).1).1⟩
          exact (Finset.card_le_card this).trans h_a_M
        by_cases hcd_adj : G.Adj c d
        · have h_c_M' : (G.neighborFinset c ∩ M').card ≤ 1 := by
            have hsub : {u₃, d} ⊆ G.neighborFinset c \ M' := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz <;> rw [hz]
              · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset c u₃).mpr ((G.adj_comm _ _).mp hc_adj3),
                  fun h => (h_not_in_N u₃ (Finset.mem_sdiff.mp h).1).2.2.2 rfl⟩
              · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset c d).mpr hcd_adj, hd_notM'⟩
            have h_card2 : 2 ≤ (G.neighborFinset c \ M').card := by
              rw [← Finset.card_pair (fun h => (h_not_in_N d hdM).2.2.2 h.symm : u₃ ≠ d)]
              exact Finset.card_le_card hsub
            have h_eq : G.neighborFinset c \ (G.neighborFinset c ∩ M') = G.neighborFinset c \ M' := by
              ext z; simp [Finset.mem_sdiff, Finset.mem_inter]
            have h_add := card_sdiff_add (Finset.inter_subset_left : G.neighborFinset c ∩ M' ⊆ G.neighborFinset c)
            rw [h_eq] at h_add
            have hdegc : (G.neighborFinset c).card = 3 := hreg c
            omega
          have h_d_M' : (G.neighborFinset d ∩ M').card ≤ 1 := by
            have hsub : {u₃, c} ⊆ G.neighborFinset d \ M' := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz <;> rw [hz]
              · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset d u₃).mpr ((G.adj_comm _ _).mp hd_adj3),
                  fun h => (h_not_in_N u₃ (Finset.mem_sdiff.mp h).1).2.2.2 rfl⟩
              · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset d c).mpr ((G.adj_comm _ _).mp hcd_adj), hc_notM'⟩
            have h_card2 : 2 ≤ (G.neighborFinset d \ M').card := by
              rw [← Finset.card_pair (fun h => (h_not_in_N c hcM).2.2.2 h.symm : u₃ ≠ c)]
              exact Finset.card_le_card hsub
            have h_eq : G.neighborFinset d \ (G.neighborFinset d ∩ M') = G.neighborFinset d \ M' := by
              ext z; simp [Finset.mem_sdiff, Finset.mem_inter]
            have h_add := card_sdiff_add (Finset.inter_subset_left : G.neighborFinset d ∩ M' ⊆ G.neighborFinset d)
            rw [h_eq] at h_add
            have hdegd : (G.neighborFinset d).card = 3 := hreg d
            omega
          have h_c_T1 : (G.neighborFinset c ∩ T₁).card ≤ 1 :=
            (Finset.card_le_card fun z hz => Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hz).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).1⟩).trans h_c_M'
          have h_d_T1 : (G.neighborFinset d ∩ T₁).card ≤ 1 :=
            (Finset.card_le_card fun z hz => Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hz).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).1⟩).trans h_d_M'
          have h_a_T1_eq : (G.neighborFinset a ∩ T₁).card = 1 := by omega
          have h_nac : ¬ G.Adj a c := by
            intro hac
            have hsub : insert c (G.neighborFinset a ∩ T₁) ⊆ G.neighborFinset a ∩ M := by
              intro z hz
              rcases Finset.mem_insert.mp hz with hzc | hz'
              · rw [hzc]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a c).mpr hac, hcM⟩
              · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz').1,
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz').2).1).1⟩
            have hc_not : c ∉ G.neighborFinset a ∩ T₁ := fun h =>
              hc_notM' (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).1
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hc_not, h_a_T1_eq] at h2
            omega
          have h_union_le : ((G.neighborFinset a ∩ T₁) ∪ (G.neighborFinset c ∩ T₁)).card ≤ 2 :=
            (Finset.card_union_le _ _).trans (by omega)
          have h_rem_pos : 0 < (T₁ \ ((G.neighborFinset a ∩ T₁) ∪ (G.neighborFinset c ∩ T₁))).card := by
            have := card_sdiff_ge T₁ ((G.neighborFinset a ∩ T₁) ∪ (G.neighborFinset c ∩ T₁))
            omega
          obtain ⟨t, ht⟩ := Finset.card_pos.mp h_rem_pos
          have htT1 : t ∈ T₁ := (Finset.mem_sdiff.mp ht).1
          have ht_not_ac : t ∉ (G.neighborFinset a ∩ T₁) ∪ (G.neighborFinset c ∩ T₁) :=
            (Finset.mem_sdiff.mp ht).2
          have h_nat : ¬ G.Adj a t := fun h =>
            ht_not_ac (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a t).mpr h, htT1⟩))
          have h_nct : ¬ G.Adj c t := fun h =>
            ht_not_ac (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c t).mpr h, htT1⟩))
          have htM' : t ∈ M' := (Finset.mem_sdiff.mp htT1).1
          have htM : t ∈ M := (Finset.mem_sdiff.mp htM').1
          have hva_ne : v ≠ a := (h_not_in_N a haM).1.symm
          have hvc_ne : v ≠ c := (h_not_in_N c hcM).1.symm
          have hvt_ne : v ≠ t := (h_not_in_N t htM).1.symm
          have hac_ne : a ≠ c := fun h => hc_notM' (h ▸ haM')
          have hat_ne : a ≠ t := by rw [hT1_er] at htT1; exact (Finset.mem_erase.mp htT1).1.symm
          have hct_ne : c ≠ t := fun h => hc_notM' (h ▸ htM')
          have h_nva : ¬ G.Adj v a := fun h => (Finset.mem_sdiff.mp haM).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr h))
          have h_nvc : ¬ G.Adj v c := fun h => (Finset.mem_sdiff.mp hcM).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v c).mpr h))
          have h_nvt : ¬ G.Adj v t := fun h => (Finset.mem_sdiff.mp htM).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v t).mpr h))
          have hQcard : ({v, a, c, t} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hva_ne, hvc_ne, hvt_ne]),
              Finset.card_insert_of_notMem (by simp [hac_ne, hat_ne]),
              Finset.card_pair hct_ne]
          obtain ⟨p, hp, q, hq, hadj⟩ := halpha {v, a, c, t} hQcard.ge
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
          all_goals first
            | exact G.ne_of_adj hadj rfl
            | exact h_nva hadj | exact h_nva ((G.adj_comm _ _).mp hadj)
            | exact h_nvc hadj | exact h_nvc ((G.adj_comm _ _).mp hadj)
            | exact h_nvt hadj | exact h_nvt ((G.adj_comm _ _).mp hadj)
            | exact h_nac hadj | exact h_nac ((G.adj_comm _ _).mp hadj)
            | exact h_nat hadj | exact h_nat ((G.adj_comm _ _).mp hadj)
            | exact h_nct hadj | exact h_nct ((G.adj_comm _ _).mp hadj)
        · have h_disj_T1 : (G.neighborFinset a ∩ T₁).card + (G.neighborFinset c ∩ T₁).card +
              (G.neighborFinset d ∩ T₁).card ≤ 3 := by
            have hd_ac : Disjoint (G.neighborFinset a ∩ T₁) (G.neighborFinset c ∩ T₁) := by
              rw [Finset.disjoint_left]
              intro t hta htc
              have htT1 := (Finset.mem_inter.mp hta).2
              have hta' := (G.mem_neighborFinset a t).mp (Finset.mem_inter.mp hta).1
              have htc' := (G.mem_neighborFinset c t).mp (Finset.mem_inter.mp htc).1
              have hsub : insert a (insert c (T₁.erase t)) ⊆ G.neighborFinset t := by
                intro z hz
                rcases Finset.mem_insert.mp hz with hza | hz1
                · rw [hza]; exact (G.mem_neighborFinset t a).mpr ((G.adj_comm _ _).mp hta')
                · rcases Finset.mem_insert.mp hz1 with hzc | hz2
                  · rw [hzc]; exact (G.mem_neighborFinset t c).mpr ((G.adj_comm _ _).mp htc')
                  · exact (G.mem_neighborFinset t z).mpr
                      (hT1_info.1 t htT1 z (Finset.mem_of_mem_erase hz2) (Finset.mem_erase.mp hz2).1.symm)
              have ha_not : a ∉ insert c (T₁.erase t) := by
                simp only [Finset.mem_insert, Finset.mem_erase, not_or]
                refine ⟨fun h => hc_notM' (h ▸ haM'), fun h => ?_⟩
                have haT1 : a ∈ T₁ := h.2
                rw [hT1_er] at haT1
                exact (Finset.mem_erase.mp haT1).1 rfl
              have hc_not : c ∉ T₁.erase t := fun h =>
                hc_notM' (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).1
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hc_not,
                Finset.card_erase_of_mem htT1, hT1_3] at hcard
              have hdegt : (G.neighborFinset t).card = 3 := hreg t
              omega
            have hd_ad : Disjoint (G.neighborFinset a ∩ T₁) (G.neighborFinset d ∩ T₁) := by
              rw [Finset.disjoint_left]
              intro t hta htd
              have htT1 := (Finset.mem_inter.mp hta).2
              have hta' := (G.mem_neighborFinset a t).mp (Finset.mem_inter.mp hta).1
              have htd' := (G.mem_neighborFinset d t).mp (Finset.mem_inter.mp htd).1
              have hsub : insert a (insert d (T₁.erase t)) ⊆ G.neighborFinset t := by
                intro z hz
                rcases Finset.mem_insert.mp hz with hza | hz1
                · rw [hza]; exact (G.mem_neighborFinset t a).mpr ((G.adj_comm _ _).mp hta')
                · rcases Finset.mem_insert.mp hz1 with hzd | hz2
                  · rw [hzd]; exact (G.mem_neighborFinset t d).mpr ((G.adj_comm _ _).mp htd')
                  · exact (G.mem_neighborFinset t z).mpr
                      (hT1_info.1 t htT1 z (Finset.mem_of_mem_erase hz2) (Finset.mem_erase.mp hz2).1.symm)
              have ha_not : a ∉ insert d (T₁.erase t) := by
                simp only [Finset.mem_insert, Finset.mem_erase, not_or]
                refine ⟨fun h => hd_notM' (h ▸ haM'), fun h => ?_⟩
                have haT1 : a ∈ T₁ := h.2
                rw [hT1_er] at haT1
                exact (Finset.mem_erase.mp haT1).1 rfl
              have hd_not : d ∉ T₁.erase t := fun h =>
                hd_notM' (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).1
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hd_not,
                Finset.card_erase_of_mem htT1, hT1_3] at hcard
              have hdegt : (G.neighborFinset t).card = 3 := hreg t
              omega
            have hd_cd : Disjoint (G.neighborFinset c ∩ T₁) (G.neighborFinset d ∩ T₁) := by
              rw [Finset.disjoint_left]
              intro t htc htd
              have htT1 := (Finset.mem_inter.mp htc).2
              have htc' := (G.mem_neighborFinset c t).mp (Finset.mem_inter.mp htc).1
              have htd' := (G.mem_neighborFinset d t).mp (Finset.mem_inter.mp htd).1
              have hsub : insert c (insert d (T₁.erase t)) ⊆ G.neighborFinset t := by
                intro z hz
                rcases Finset.mem_insert.mp hz with hzc | hz1
                · rw [hzc]; exact (G.mem_neighborFinset t c).mpr ((G.adj_comm _ _).mp htc')
                · rcases Finset.mem_insert.mp hz1 with hzd | hz2
                  · rw [hzd]; exact (G.mem_neighborFinset t d).mpr ((G.adj_comm _ _).mp htd')
                  · exact (G.mem_neighborFinset t z).mpr
                      (hT1_info.1 t htT1 z (Finset.mem_of_mem_erase hz2) (Finset.mem_erase.mp hz2).1.symm)
              have hc_not : c ∉ insert d (T₁.erase t) := by
                simp only [Finset.mem_insert, Finset.mem_erase, not_or]
                exact ⟨hcd_ne, fun h => hc_notM' (Finset.mem_sdiff.mp h.2).1⟩
              have hd_not : d ∉ T₁.erase t := fun h =>
                hd_notM' (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).1
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hc_not, Finset.card_insert_of_notMem hd_not,
                Finset.card_erase_of_mem htT1, hT1_3] at hcard
              have hdegt : (G.neighborFinset t).card = 3 := hreg t
              omega
            have hd_acd : Disjoint (G.neighborFinset a ∩ T₁ ∪ G.neighborFinset c ∩ T₁)
                (G.neighborFinset d ∩ T₁) := Finset.disjoint_union_left.mpr ⟨hd_ad, hd_cd⟩
            have hsub : (G.neighborFinset a ∩ T₁ ∪ G.neighborFinset c ∩ T₁) ∪
                (G.neighborFinset d ∩ T₁) ⊆ T₁ :=
              Finset.union_subset (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
                Finset.inter_subset_right
            have hle := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hd_acd, Finset.card_union_of_disjoint hd_ac, hT1_3] at hle
            exact hle
          have h_u1_M_1 : G.neighborFinset u₁ ∩ M = {a} := by
            have hsub : G.neighborFinset u₁ ∩ M' ⊆ G.neighborFinset u₁ ∩ M :=
              fun z hz => Finset.mem_inter.mpr
                ⟨(Finset.mem_inter.mp hz).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).1⟩
            have h_u1_M_le : (G.neighborFinset u₁ ∩ M).card ≤ 1 := by
              have hsub2 : {v, u₂} ⊆ G.neighborFinset u₁ \ M := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with hz | hz <;> rw [hz]
                · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₁ v).mpr ((G.adj_comm _ _).mp hv1),
                    fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v N)⟩
                · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₁ u₂).mpr h_adj12,
                    fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hu₂)⟩
              have h_card2 : 2 ≤ (G.neighborFinset u₁ \ M).card := by
                rw [← Finset.card_pair hv_ne2]; exact Finset.card_le_card hsub2
              have h_eq : G.neighborFinset u₁ \ (G.neighborFinset u₁ ∩ M) = G.neighborFinset u₁ \ M := by
                ext z; simp [Finset.mem_sdiff, Finset.mem_inter]
              have h_add := card_sdiff_add (Finset.inter_subset_left : G.neighborFinset u₁ ∩ M ⊆ G.neighborFinset u₁)
              rw [h_eq] at h_add
              have hdeg1 : (G.neighborFinset u₁).card = 3 := hreg u₁
              omega
            rw [← ha_eq]
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have h_u2_M_1 : G.neighborFinset u₂ ∩ M = {a} := by
            have hsub : G.neighborFinset u₂ ∩ M' ⊆ G.neighborFinset u₂ ∩ M :=
              fun z hz => Finset.mem_inter.mpr
                ⟨(Finset.mem_inter.mp hz).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).1⟩
            have h_u2_M_le : (G.neighborFinset u₂ ∩ M).card ≤ 1 := by
              have hsub2 : {v, u₁} ⊆ G.neighborFinset u₂ \ M := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with hz | hz <;> rw [hz]
                · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₂ v).mpr ((G.adj_comm _ _).mp hv2),
                    fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v N)⟩
                · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u₂ u₁).mpr ((G.adj_comm _ _).mp h_adj12),
                    fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hu₁)⟩
              have h_card2 : 2 ≤ (G.neighborFinset u₂ \ M).card := by
                rw [← Finset.card_pair hv_ne1]; exact Finset.card_le_card hsub2
              have h_eq : G.neighborFinset u₂ \ (G.neighborFinset u₂ ∩ M) = G.neighborFinset u₂ \ M := by
                ext z; simp [Finset.mem_sdiff, Finset.mem_inter]
              have h_add := card_sdiff_add (Finset.inter_subset_left : G.neighborFinset u₂ ∩ M ⊆ G.neighborFinset u₂)
              rw [h_eq] at h_add
              have hdeg2 : (G.neighborFinset u₂).card = 3 := hreg u₂
              omega
            rw [← hb_eq]
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have h_nbr_M' : ∀ z ∈ C, (G.neighborFinset z ∩ M').card = 2 := by
            intro z hzC
            have hzM : z ∈ M := (Finset.mem_sdiff.mp hzC).1
            have hz_notM' : z ∉ M' := (Finset.mem_sdiff.mp hzC).2
            have hz_adj3 : G.Adj u₃ z := h_u3_C z hzC
            have h_sub_all : G.neighborFinset z ⊆ insert u₃ M' := by
              intro w hw
              have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp hw
              by_cases hwM' : w ∈ M'
              · exact Finset.mem_insert_of_mem hwM'
              · rw [Finset.mem_insert]
                left
                by_contra hwu3
                have hw_not_M : w ∉ M := by
                  intro hwM
                  have hwC : w ∈ C := Finset.mem_sdiff.mpr ⟨hwM, hwM'⟩
                  rw [hC_eq] at hzC hwC
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hzC hwC
                  rcases hzC with rfl | rfl <;> rcases hwC with rfl | rfl
                  · exact G.ne_of_adj hzw rfl
                  · exact hcd_adj hzw
                  · exact hcd_adj ((G.adj_comm _ _).mp hzw)
                  · exact G.ne_of_adj hzw rfl
                have h_in_ins : w ∈ insert v N := by
                  by_contra hni; exact hw_not_M (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hni⟩)
                rcases Finset.mem_insert.mp h_in_ins with hwv | hwN
                · rw [hwv] at hzw
                  exact (Finset.mem_sdiff.mp hzM).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr ((G.adj_comm _ _).mp hzw)))
                · have : w = u₁ ∨ w = u₂ := by
                    by_contra h12'
                    push_neg at h12'
                    have : w ∈ (N.erase u₁).erase u₂ :=
                      Finset.mem_erase.mpr ⟨h12'.2, Finset.mem_erase.mpr ⟨h12'.1, hwN⟩⟩
                    rw [hu₃_eq, Finset.mem_singleton] at this
                    exact hwu3 this
                  rcases this with hwu | hwu
                  · rw [hwu] at hzw
                    have : z ∈ G.neighborFinset u₁ ∩ M := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ z).mpr ((G.adj_comm _ _).mp hzw), hzM⟩
                    rw [h_u1_M_1, Finset.mem_singleton] at this
                    exact hz_notM' (this ▸ haM')
                  · rw [hwu] at hzw
                    have : z ∈ G.neighborFinset u₂ ∩ M := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ z).mpr ((G.adj_comm _ _).mp hzw), hzM⟩
                    rw [h_u2_M_1, Finset.mem_singleton] at this
                    exact hz_notM' (this ▸ haM')
            have hu3_in : u₃ ∈ G.neighborFinset z := (G.mem_neighborFinset z u₃).mpr ((G.adj_comm _ _).mp hz_adj3)
            have h_eq_er : G.neighborFinset z \ {u₃} = G.neighborFinset z ∩ M' := by
              ext w
              simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_inter]
              constructor
              · rintro ⟨hw, hwu3⟩
                rcases Finset.mem_insert.mp (h_sub_all hw) with rfl | hwM'
                · exact absurd rfl hwu3
                · exact ⟨hw, hwM'⟩
              · rintro ⟨hw, hwM'⟩
                exact ⟨hw, fun h => (h_not_in_N u₃ (Finset.mem_sdiff.mp (h ▸ hwM')).1).2.2.2 rfl⟩
            have h_add := card_sdiff_add (Finset.singleton_subset_iff.mpr hu3_in)
            rw [h_eq_er, Finset.card_singleton] at h_add
            have hdegz : (G.neighborFinset z).card = 3 := hreg z
            omega
          have hc_full : (G.neighborFinset c ∩ M').card = 2 := h_nbr_M' c (by rw [hC_eq]; simp)
          have hd_full : (G.neighborFinset d ∩ M').card = 2 := h_nbr_M' d (by rw [hC_eq]; simp)
          have h_split_M' : ∀ z : V, (G.neighborFinset z ∩ M').card =
              (if G.Adj z a then 1 else 0) + (G.neighborFinset z ∩ T₁).card := by
            intro z
            have hM'_eq : M' = insert a T₁ := by
              rw [hT1_er, Finset.insert_erase haM']
            have ha_not_T1 : a ∉ T₁ := by rw [hT1_er]; exact Finset.notMem_erase a M'
            have h_int : G.neighborFinset z ∩ M' =
                (if G.Adj z a then {a} else ∅) ∪ (G.neighborFinset z ∩ T₁) := by
              rw [hM'_eq]
              ext w
              by_cases hwa : G.Adj z a <;> simp only [hwa, ↓reduceIte, Finset.mem_inter,
                Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
                SimpleGraph.mem_neighborFinset, false_or]
              · constructor
                · rintro ⟨hzw, rfl | hwT1⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hzw, hwT1⟩
                · rintro (rfl | ⟨hzw, hwT1⟩)
                  · exact ⟨hwa, Or.inl rfl⟩
                  · exact ⟨hzw, Or.inr hwT1⟩
              · constructor
                · rintro ⟨hzw, rfl | hwT1⟩
                  · exact absurd hzw hwa
                  · exact ⟨hzw, hwT1⟩
                · rintro ⟨hzw, hwT1⟩
                  exact ⟨hzw, Or.inr hwT1⟩
            have h_disj : Disjoint (if G.Adj z a then ({a} : Finset V) else ∅) (G.neighborFinset z ∩ T₁) := by
              by_cases hwa : G.Adj z a <;> simp [hwa, ha_not_T1]
            rw [h_int, Finset.card_union_of_disjoint h_disj]
            by_cases hwa : G.Adj z a <;> simp [hwa]
          have hc_split := h_split_M' c
          have hd_split := h_split_M' d
          have h_a_adj_cd : G.Adj a c ∨ G.Adj a d := by
            by_contra h_none
            push_neg at h_none
            have h1 : ¬ G.Adj c a := fun h => h_none.1 ((G.adj_comm _ _).mp h)
            have h2 : ¬ G.Adj d a := fun h => h_none.2 ((G.adj_comm _ _).mp h)
            simp only [h1, h2, ↓reduceIte, zero_add] at hc_split hd_split
            omega
          have h_choose_ef : ∃ e f : V, e ∈ C ∧ f ∈ C ∧ e ≠ f ∧ G.Adj a e ∧ ¬ G.Adj a f := by
            rcases h_a_adj_cd with hac | had
            · have h_nad : ¬ G.Adj a d := by
                intro had
                have hsub : ({c, d} : Finset V) ⊆ G.neighborFinset a ∩ M := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with hz | hz <;> rw [hz]
                  · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a c).mpr hac, hcM⟩
                  · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a d).mpr had, hdM⟩
                have h2 := Finset.card_le_card hsub
                rw [Finset.card_pair hcd_ne] at h2
                omega
              exact ⟨c, d, by rw [hC_eq]; simp, by rw [hC_eq]; simp, hcd_ne, hac, h_nad⟩
            · have h_nac : ¬ G.Adj a c := by
                intro hac
                have hsub : ({c, d} : Finset V) ⊆ G.neighborFinset a ∩ M := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with hz | hz <;> rw [hz]
                  · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a c).mpr hac, hcM⟩
                  · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a d).mpr had, hdM⟩
                have h2 := Finset.card_le_card hsub
                rw [Finset.card_pair hcd_ne] at h2
                omega
              exact ⟨d, c, by rw [hC_eq]; simp, by rw [hC_eq]; simp, hcd_ne.symm, had, h_nac⟩
          obtain ⟨e, f, heC, hfC, hef_ne, hae, hnaf⟩ := h_choose_ef
          have heM : e ∈ M := (Finset.mem_sdiff.mp heC).1
          have hfM : f ∈ M := (Finset.mem_sdiff.mp hfC).1
          have hf_notM' : f ∉ M' := (Finset.mem_sdiff.mp hfC).2
          have h_a_T1_0 : (G.neighborFinset a ∩ T₁).card = 0 := by
            by_contra hpos
            obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a ∩ T₁).card)
            have htT1 := (Finset.mem_inter.mp ht).2
            have hat := (G.mem_neighborFinset a t).mp (Finset.mem_inter.mp ht).1
            have he_not_T1 : e ∉ T₁ := fun h => (Finset.mem_sdiff.mp heC).2 (Finset.mem_sdiff.mp h).1
            have hsub : ({e, t} : Finset V) ⊆ G.neighborFinset a ∩ M := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz <;> rw [hz]
              · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a e).mpr hae, heM⟩
              · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a t).mpr hat,
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp htT1).1).1⟩
            have het : e ≠ t := fun h => he_not_T1 (h ▸ htT1)
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_pair het] at h2
            omega
          have h_f_T1_2 : (G.neighborFinset f ∩ T₁).card = 2 := by
            have hf_full : (G.neighborFinset f ∩ M').card = 2 := h_nbr_M' f hfC
            have hf_split := h_split_M' f
            have hfa : ¬ G.Adj f a := fun h => hnaf ((G.adj_comm _ _).mp h)
            simp only [hfa, ↓reduceIte, zero_add] at hf_split
            omega
          have h_rem_pos : 0 < (T₁ \ (G.neighborFinset f ∩ T₁)).card := by
            have := card_sdiff_ge T₁ (G.neighborFinset f ∩ T₁)
            omega
          obtain ⟨t, ht⟩ := Finset.card_pos.mp h_rem_pos
          have htT1 : t ∈ T₁ := (Finset.mem_sdiff.mp ht).1
          have h_nft : ¬ G.Adj f t := fun h =>
            (Finset.mem_sdiff.mp ht).2 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset f t).mpr h, htT1⟩)
          have h_nat : ¬ G.Adj a t := fun h => by
            have : t ∈ G.neighborFinset a ∩ T₁ :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a t).mpr h, htT1⟩
            have h_empty : G.neighborFinset a ∩ T₁ = ∅ := Finset.card_eq_zero.mp h_a_T1_0
            rw [h_empty] at this
            exact Finset.notMem_empty t this
          have htM' : t ∈ M' := (Finset.mem_sdiff.mp htT1).1
          have htM : t ∈ M := (Finset.mem_sdiff.mp htM').1
          have hva_ne : v ≠ a := (h_not_in_N a haM).1.symm
          have hvf_ne : v ≠ f := (h_not_in_N f hfM).1.symm
          have hvt_ne : v ≠ t := (h_not_in_N t htM).1.symm
          have haf_ne : a ≠ f := fun h => hf_notM' (h ▸ haM')
          have hat_ne : a ≠ t := by rw [hT1_er] at htT1; exact (Finset.mem_erase.mp htT1).1.symm
          have hft_ne : f ≠ t := fun h => hf_notM' (h ▸ htM')
          have h_nva : ¬ G.Adj v a := fun h => (Finset.mem_sdiff.mp haM).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr h))
          have h_nvf : ¬ G.Adj v f := fun h => (Finset.mem_sdiff.mp hfM).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v f).mpr h))
          have h_nvt : ¬ G.Adj v t := fun h => (Finset.mem_sdiff.mp htM).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v t).mpr h))
          have hQcard : ({v, a, f, t} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hva_ne, hvf_ne, hvt_ne]),
              Finset.card_insert_of_notMem (by simp [haf_ne, hat_ne]),
              Finset.card_pair hft_ne]
          obtain ⟨p, hp, q, hq, hadj⟩ := halpha {v, a, f, t} hQcard.ge
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
          all_goals first
            | exact G.ne_of_adj hadj rfl
            | exact h_nva hadj | exact h_nva ((G.adj_comm _ _).mp hadj)
            | exact h_nvf hadj | exact h_nvf ((G.adj_comm _ _).mp hadj)
            | exact h_nvt hadj | exact h_nvt ((G.adj_comm _ _).mp hadj)
            | exact hnaf hadj | exact hnaf ((G.adj_comm _ _).mp hadj)
            | exact h_nat hadj | exact h_nat ((G.adj_comm _ _).mp hadj)
            | exact h_nft hadj | exact h_nft ((G.adj_comm _ _).mp hadj)
      · by_cases hab_adj : G.Adj a b
        · have h_M'_clique : ∀ x ∈ M', ∀ y ∈ M', x ≠ y → G.Adj x y := by
            intro x hx y hy hxy
            by_cases hxa : x = a
            · by_cases hyb : y = b
              · rw [hxa, hyb]; exact hab_adj
              · have hxT2 : a ∈ T₂ := by rw [hT2_er]; exact Finset.mem_erase.mpr ⟨hab, haM'⟩
                have hyT2 : y ∈ T₂ := by rw [hT2_er]; exact Finset.mem_erase.mpr ⟨hyb, hy⟩
                rw [hxa]; exact hT2_info.1 a hxT2 y hyT2 (hxa ▸ hxy)
            · by_cases hya : y = a
              · by_cases hxb : x = b
                · rw [hxb, hya]; exact (G.adj_comm _ _).mp hab_adj
                · have hxT2 : x ∈ T₂ := by rw [hT2_er]; exact Finset.mem_erase.mpr ⟨hxb, hx⟩
                  have hyT2 : a ∈ T₂ := by rw [hT2_er]; exact Finset.mem_erase.mpr ⟨hab, haM'⟩
                  rw [hya]; exact hT2_info.1 x hxT2 a hyT2 (hya ▸ hxy)
              · have hxT1 : x ∈ T₁ := by rw [hT1_er]; exact Finset.mem_erase.mpr ⟨hxa, hx⟩
                have hyT1 : y ∈ T₁ := by rw [hT1_er]; exact Finset.mem_erase.mpr ⟨hya, hy⟩
                exact hT1_info.1 x hxT1 y hyT1 hxy
          exact absurd (h_not_k4_set M' h_M'_clique) (by omega)
        · have h_diff_pos : 0 < (M \ M').card := by
            have h1 : (M \ M').card + M'.card = M.card :=
              @card_sdiff_add V _ M M' (Finset.sdiff_subset : M' ⊆ M)
            rw [hM'4, hMcard] at h1
            have h2 : (M \ M').card = 2 := Nat.add_right_cancel h1
            rw [h2]
            decide
          obtain ⟨e, he⟩ := Finset.card_pos.mp h_diff_pos
          have heM : e ∈ M := (Finset.mem_sdiff.mp he).1
          have he_notM' : e ∉ M' := (Finset.mem_sdiff.mp he).2
          have haM : a ∈ M := (Finset.mem_sdiff.mp haM').1
          have hbM : b ∈ M := (Finset.mem_sdiff.mp hbM').1
          have h_nae : ¬ G.Adj a e := by
            intro hae
            have haT2 : a ∈ T₂ := by rw [hT2_er]; exact Finset.mem_erase.mpr ⟨hab, haM'⟩
            have hsub_a : insert u₁ (T₂.erase a) ⊆ G.neighborFinset a := by
              intro z hz
              rcases Finset.mem_insert.mp hz with hzu | hzT
              · rw [hzu]; exact (G.mem_neighborFinset a u₁).mpr ((G.adj_comm _ _).mp ha_adj)
              · exact (G.mem_neighborFinset a z).mpr
                  (hT2_info.1 a haT2 z (Finset.mem_of_mem_erase hzT) (Finset.mem_erase.mp hzT).1.symm)
            have hu1_not : u₁ ∉ T₂.erase a := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).1).1).2
                (Finset.mem_insert_of_mem hu₁)
            have hcard_a : (insert u₁ (T₂.erase a)).card = 3 := by
              rw [Finset.card_insert_of_notMem hu1_not, Finset.card_erase_of_mem haT2, hT2_3]
            have hdega : (G.neighborFinset a).card = 3 := hreg a
            have heq_a : G.neighborFinset a = insert u₁ (T₂.erase a) :=
              (Finset.eq_of_subset_of_card_le hsub_a (by rw [hcard_a, hdega])).symm
            have he_mem : e ∈ insert u₁ (T₂.erase a) := by
              rw [← heq_a, G.mem_neighborFinset]; exact hae
            rcases Finset.mem_insert.mp he_mem with he_eq | heT
            · rw [he_eq] at heM
              exact (Finset.mem_sdiff.mp heM).2 (Finset.mem_insert_of_mem hu₁)
            · exact he_notM' (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase heT)).1
          have h_nbe : ¬ G.Adj b e := by
            intro hbe
            have hbT1 : b ∈ T₁ := by rw [hT1_er]; exact Finset.mem_erase.mpr ⟨Ne.symm hab, hbM'⟩
            have hsub_b : insert u₂ (T₁.erase b) ⊆ G.neighborFinset b := by
              intro z hz
              rcases Finset.mem_insert.mp hz with hzu | hzT
              · rw [hzu]; exact (G.mem_neighborFinset b u₂).mpr ((G.adj_comm _ _).mp hb_adj)
              · exact (G.mem_neighborFinset b z).mpr
                  (hT1_info.1 b hbT1 z (Finset.mem_of_mem_erase hzT) (Finset.mem_erase.mp hzT).1.symm)
            have hu2_not : u₂ ∉ T₁.erase b := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h)).1).1).2
                (Finset.mem_insert_of_mem hu₂)
            have hcard_b : (insert u₂ (T₁.erase b)).card = 3 := by
              rw [Finset.card_insert_of_notMem hu2_not, Finset.card_erase_of_mem hbT1, hT1_3]
            have hdegb : (G.neighborFinset b).card = 3 := hreg b
            have heq_b : G.neighborFinset b = insert u₂ (T₁.erase b) :=
              (Finset.eq_of_subset_of_card_le hsub_b (by rw [hcard_b, hdegb])).symm
            have he_mem : e ∈ insert u₂ (T₁.erase b) := by
              rw [← heq_b, G.mem_neighborFinset]; exact hbe
            rcases Finset.mem_insert.mp he_mem with he_eq | heT
            · rw [he_eq] at heM
              exact (Finset.mem_sdiff.mp heM).2 (Finset.mem_insert_of_mem hu₂)
            · exact he_notM' (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase heT)).1
          have hva_ne : v ≠ a := fun h => (Finset.mem_sdiff.mp haM).2 (h ▸ Finset.mem_insert_self v N)
          have hvb_ne : v ≠ b := fun h => (Finset.mem_sdiff.mp hbM).2 (h ▸ Finset.mem_insert_self v N)
          have hve_ne : v ≠ e := fun h => (Finset.mem_sdiff.mp heM).2 (h ▸ Finset.mem_insert_self v N)
          have hae_ne : a ≠ e := fun h => he_notM' (h ▸ haM')
          have hbe_ne : b ≠ e := fun h => he_notM' (h ▸ hbM')
          have h_nva : ¬ G.Adj v a := fun h => (Finset.mem_sdiff.mp haM).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr h))
          have h_nvb : ¬ G.Adj v b := fun h => (Finset.mem_sdiff.mp hbM).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr h))
          have h_nve : ¬ G.Adj v e := fun h => (Finset.mem_sdiff.mp heM).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v e).mpr h))
          have hQcard : ({v, a, b, e} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hva_ne, hvb_ne, hve_ne]),
              Finset.card_insert_of_notMem (by simp [hab, hae_ne]),
              Finset.card_pair hbe_ne]
          obtain ⟨p, hp, q, hq, hadj⟩ := halpha {v, a, b, e} hQcard.ge
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
          all_goals first
            | exact G.ne_of_adj hadj rfl
            | exact h_nva hadj | exact h_nva ((G.adj_comm _ _).mp hadj)
            | exact h_nvb hadj | exact h_nvb ((G.adj_comm _ _).mp hadj)
            | exact h_nve hadj | exact h_nve ((G.adj_comm _ _).mp hadj)
            | exact hab_adj hadj | exact hab_adj ((G.adj_comm _ _).mp hadj)
            | exact h_nae hadj | exact h_nae ((G.adj_comm _ _).mp hadj)
            | exact h_nbe hadj | exact h_nbe ((G.adj_comm _ _).mp hadj)
  · push_neg at h_edge_N
    exact no_edge_in_N_case hV G hreg hk4 halpha v h_edge_N

theorem solution : type_of% @Erdos617.erdos_617.variants.r_eq_3 := by
  intro _ _ V _ _ hV coloring
  norm_num at hV
  by_contra h_none
  have hnm : NoMissing4 V coloring := by
    intro S hS k
    by_contra h_miss
    push_neg at h_miss
    exact h_none ⟨S, k, hS, h_miss⟩
  have hdeg : ∀ v : V, (colorGraph coloring 0).degree v = 3 := by
    intro v
    have h0_ge := deg_ge_three hV hnm v 0
    have h1_ge := deg_ge_three hV hnm v 1
    have h2_ge := deg_ge_three hV hnm v 2
    have h_sum : ((colorGraph coloring 0).neighborFinset v).card +
        ((colorGraph coloring 1).neighborFinset v).card +
        ((colorGraph coloring 2).neighborFinset v).card = 9 := by
      have hunion : Finset.univ.erase v =
          (colorGraph coloring 0).neighborFinset v ∪
          (colorGraph coloring 1).neighborFinset v ∪
          (colorGraph coloring 2).neighborFinset v := by
        ext u
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union]
        rw [(colorGraph coloring 0).mem_neighborFinset,
            (colorGraph coloring 1).mem_neighborFinset,
            (colorGraph coloring 2).mem_neighborFinset]
        dsimp [colorGraph]
        constructor
        · intro huv
          have h012 : coloring s(v, u) = 0 ∨ coloring s(v, u) = 1 ∨ coloring s(v, u) = 2 := by
            generalize coloring s(v, u) = x
            fin_cases x <;> simp
          rcases h012 with h | h | h
          · exact Or.inl (Or.inl ⟨Ne.symm huv, h⟩)
          · exact Or.inl (Or.inr ⟨Ne.symm huv, h⟩)
          · exact Or.inr ⟨Ne.symm huv, h⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact Ne.symm h
      have hd01 : Disjoint ((colorGraph coloring 0).neighborFinset v)
          ((colorGraph coloring 1).neighborFinset v) := by
        rw [Finset.disjoint_left]; intro u hu0 hu1
        have h0 := ((colorGraph coloring 0).mem_neighborFinset v u).mp hu0
        have h1 := ((colorGraph coloring 1).mem_neighborFinset v u).mp hu1
        exact absurd (h0.2.symm.trans h1.2) (by decide)
      have hd012 : Disjoint ((colorGraph coloring 0).neighborFinset v ∪
          (colorGraph coloring 1).neighborFinset v)
          ((colorGraph coloring 2).neighborFinset v) := by
        rw [Finset.disjoint_left]; intro u hu01 hu2
        have h2 := ((colorGraph coloring 2).mem_neighborFinset v u).mp hu2
        rcases Finset.mem_union.mp hu01 with hu0 | hu1
        · exact absurd ((((colorGraph coloring 0).mem_neighborFinset v u).mp hu0).2.symm.trans h2.2) (by decide)
        · exact absurd ((((colorGraph coloring 1).mem_neighborFinset v u).mp hu1).2.symm.trans h2.2) (by decide)
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hV,
        Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01] at hcard
      omega
    change ((colorGraph coloring 0).neighborFinset v).card = 3
    omega
  exact no_regular3_k4free_alpha3 hV (colorGraph coloring 0) hdeg
    (fun S hS => no_k4_of_noMissing4 hnm 0 hS)
    (fun S hS => no_indep4_of_noMissing4 hnm 0 hS)

end Submission