import FormalConjectures.ErdosProblems.«210»

namespace Submission

open EuclideanGeometry Erdos210

open scoped Classical

private noncomputable def p0 : ℝ² := !₂[(0 : ℝ), 0]
private noncomputable def p1 : ℝ² := !₂[(6 : ℝ), 0]
private noncomputable def p2 : ℝ² := !₂[(0 : ℝ), 6]
private noncomputable def p3 : ℝ² := !₂[(3 : ℝ), 0]
private noncomputable def p4 : ℝ² := !₂[(0 : ℝ), 3]
private noncomputable def p5 : ℝ² := !₂[(3 : ℝ), 3]
private noncomputable def p6 : ℝ² := !₂[(2 : ℝ), 2]

private noncomputable def kmPt (i : Fin 7) : ℝ² :=
  match i with
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | 3 => p3
  | 4 => p4
  | 5 => p5
  | 6 => p6

private lemma kmPt_injective : Function.Injective kmPt := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso
       first
       | (have h0 := congrArg (fun p : ℝ² => p 0) h
          norm_num [kmPt, p0, p1, p2, p3, p4, p5, p6] at h0; done)
       | (have h1 := congrArg (fun p : ℝ² => p 1) h
          norm_num [kmPt, p0, p1, p2, p3, p4, p5, p6] at h1; done))

private noncomputable def km7 : Finset ℝ² :=
  Finset.univ.image kmPt

private lemma km7_card : km7.card = 7 := by
  rw [km7, Finset.card_image_of_injective _ kmPt_injective, Finset.card_fin]

private lemma kmPt_mem_km7 (i : Fin 7) : kmPt i ∈ km7 :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

private lemma km7_not_collinear : ¬ Collinear ℝ (km7 : Set ℝ²) := by
  intro h
  have heq : kmPt 0 ≠ kmPt 1 := kmPt_injective.ne (by decide)
  have hm : kmPt 2 ∈ line[ℝ, kmPt 0, kmPt 1] :=
    h.mem_affineSpan_of_mem_of_ne
      (Finset.mem_coe.mpr (kmPt_mem_km7 0))
      (Finset.mem_coe.mpr (kmPt_mem_km7 1))
      (Finset.mem_coe.mpr (kmPt_mem_km7 2))
      heq
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  have := congrArg (fun p : ℝ² => p 1) ht
  norm_num [kmPt, p0, p1, p2, AffineMap.lineMap_apply] at this

private lemma mem_line_left (a b : ℝ²) : a ∈ line[ℝ, a, b] :=
  mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨0, by simp⟩

private lemma mem_line_right (a b : ℝ²) : b ∈ line[ℝ, a, b] :=
  mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨1, by simp⟩

private lemma card_filter_ge_three_of_triple
    {s : Finset ℝ²} {u v w a b : ℝ²}
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hcol : w ∈ line[ℝ, u, v])
    (ha : a = u ∨ a = v ∨ a = w)
    (hb : b = u ∨ b = v ∨ b = w)
    (hab : a ≠ b) :
    3 ≤ (s.filter (· ∈ line[ℝ, a, b])).card := by
  have haL : a ∈ line[ℝ, u, v] := by
    rcases ha with h | h | h
    · rw [h]; exact mem_line_left u v
    · rw [h]; exact mem_line_right u v
    · rw [h]; exact hcol
  have hbL : b ∈ line[ℝ, u, v] := by
    rcases hb with h | h | h
    · rw [h]; exact mem_line_left u v
    · rw [h]; exact mem_line_right u v
    · rw [h]; exact hcol
  rw [affineSpan_pair_eq_of_mem_of_mem_of_ne haL hbL hab]
  have hsub : ({u, v, w} : Finset ℝ²) ⊆ s.filter (· ∈ line[ℝ, u, v]) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h
    · rw [h]; exact Finset.mem_filter.mpr ⟨hu, mem_line_left u v⟩
    · rw [h]; exact Finset.mem_filter.mpr ⟨hv, mem_line_right u v⟩
    · rw [h]; exact Finset.mem_filter.mpr ⟨hw, hcol⟩
  have hcard : ({u, v, w} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]
    simp [huv, huw]
  exact hcard ▸ Finset.card_le_card hsub

private lemma km_col (i j k : Fin 7) (t : ℝ)
    (h : ∀ idx : Fin 2, AffineMap.lineMap (kmPt i) (kmPt j) t idx = kmPt k idx) :
    kmPt k ∈ line[ℝ, kmPt i, kmPt j] := by
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, ?_⟩
  ext idx
  exact h idx

private lemma km_col_013 : kmPt 3 ∈ line[ℝ, kmPt 0, kmPt 1] :=
  km_col 0 1 3 (1 / 2) (fun idx => by
    fin_cases idx <;> norm_num [kmPt, p0, p1, p3, AffineMap.lineMap_apply])

private lemma km_col_024 : kmPt 4 ∈ line[ℝ, kmPt 0, kmPt 2] :=
  km_col 0 2 4 (1 / 2) (fun idx => by
    fin_cases idx <;> norm_num [kmPt, p0, p2, p4, AffineMap.lineMap_apply])

private lemma km_col_125 : kmPt 5 ∈ line[ℝ, kmPt 1, kmPt 2] :=
  km_col 1 2 5 (1 / 2) (fun idx => by
    fin_cases idx <;> norm_num [kmPt, p1, p2, p5, AffineMap.lineMap_apply])

private lemma km_col_056 : kmPt 6 ∈ line[ℝ, kmPt 0, kmPt 5] :=
  km_col 0 5 6 (2 / 3) (fun idx => by
    fin_cases idx <;> norm_num [kmPt, p0, p5, p6, AffineMap.lineMap_apply])

private lemma km_col_146 : kmPt 6 ∈ line[ℝ, kmPt 1, kmPt 4] :=
  km_col 1 4 6 (2 / 3) (fun idx => by
    fin_cases idx <;> norm_num [kmPt, p1, p4, p6, AffineMap.lineMap_apply])

private lemma km_col_236 : kmPt 6 ∈ line[ℝ, kmPt 2, kmPt 3] :=
  km_col 2 3 6 (2 / 3) (fun idx => by
    fin_cases idx <;> norm_num [kmPt, p2, p3, p6, AffineMap.lineMap_apply])

private lemma km_triple_mem {u v w : Fin 7}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hcol : kmPt w ∈ line[ℝ, kmPt u, kmPt v])
    {i j : Fin 7} (hi : i = u ∨ i = v ∨ i = w) (hj : j = u ∨ j = v ∨ j = w) (hij : i ≠ j) :
    3 ≤ (km7.filter (· ∈ line[ℝ, kmPt i, kmPt j])).card :=
  card_filter_ge_three_of_triple (kmPt_mem_km7 u) (kmPt_mem_km7 v) (kmPt_mem_km7 w)
    (kmPt_injective.ne huv) (kmPt_injective.ne huw) (kmPt_injective.ne hvw) hcol
    (hi.elim (fun h => Or.inl (congrArg kmPt h))
      (fun h => Or.inr (h.elim (fun h => Or.inl (congrArg kmPt h))
        (fun h => Or.inr (congrArg kmPt h)))))
    (hj.elim (fun h => Or.inl (congrArg kmPt h))
      (fun h => Or.inr (h.elim (fun h => Or.inl (congrArg kmPt h))
        (fun h => Or.inr (congrArg kmPt h)))))
    (kmPt_injective.ne hij)

private lemma ordinaryLines_km7_subset :
    ordinaryLines km7 ⊆
      {line[ℝ, kmPt 3, kmPt 4], line[ℝ, kmPt 4, kmPt 5], line[ℝ, kmPt 3, kmPt 5]} := by
  intro L hL
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hord⟩ := mem_ordinaryLines.mp hL
  rw [km7, Finset.mem_image] at ha hb
  obtain ⟨i, _, rfl⟩ := ha
  obtain ⟨j, _, rfl⟩ := hb
  have hne : i ≠ j := fun hij => hab (congrArg kmPt hij)
  have hnot3 : ¬ (3 ≤ (km7.filter (· ∈ line[ℝ, kmPt i, kmPt j])).card) := by
    have : (km7.filter (· ∈ line[ℝ, kmPt i, kmPt j])).card = 2 := hord
    omega
  fin_cases i <;> fin_cases j <;> dsimp at * <;>
    first
    | exact absurd rfl hne
    | (simp; done)
    | (simp only [Finset.mem_insert, Finset.mem_singleton]
       rw [AffineSubspace.affineSpan_pair_comm]; simp; done)
    | (exfalso; apply hnot3
       apply km_triple_mem (u := 0) (v := 1) (w := 3) (by decide) (by decide) (by decide) km_col_013 <;>
         first | exact hne | decide)
    | (exfalso; apply hnot3
       apply km_triple_mem (u := 0) (v := 2) (w := 4) (by decide) (by decide) (by decide) km_col_024 <;>
         first | exact hne | decide)
    | (exfalso; apply hnot3
       apply km_triple_mem (u := 1) (v := 2) (w := 5) (by decide) (by decide) (by decide) km_col_125 <;>
         first | exact hne | decide)
    | (exfalso; apply hnot3
       apply km_triple_mem (u := 0) (v := 5) (w := 6) (by decide) (by decide) (by decide) km_col_056 <;>
         first | exact hne | decide)
    | (exfalso; apply hnot3
       apply km_triple_mem (u := 1) (v := 4) (w := 6) (by decide) (by decide) (by decide) km_col_146 <;>
         first | exact hne | decide)
    | (exfalso; apply hnot3
       apply km_triple_mem (u := 2) (v := 3) (w := 6) (by decide) (by decide) (by decide) km_col_236 <;>
         first | exact hne | decide)

private lemma f_seven_le : f 7 ≤ 3 := by
  refine (f_le km7_card km7_not_collinear).trans ?_
  calc
    (ordinaryLines km7).card
        ≤ ({line[ℝ, kmPt 3, kmPt 4], line[ℝ, kmPt 4, kmPt 5], line[ℝ, kmPt 3, kmPt 5]} :
            Finset (AffineSubspace ℝ ℝ²)).card :=
          Finset.card_le_card ordinaryLines_km7_subset
    _ ≤ 3 := by
          refine (Finset.card_insert_le _ _).trans ?_
          refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
          simp

private lemma not_subset_line_of_not_collinear
    {s : Finset ℝ²} (hs : ¬ Collinear ℝ (s : Set ℝ²)) (a b : ℝ²) :
    ¬ ∀ x ∈ s, x ∈ line[ℝ, a, b] := by
  intro h
  apply hs
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h x hx)
  refine ⟨t, ?_⟩
  rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub]

private lemma lower_bound_seven
    (s : Finset ℝ²) (hs : s.card = 7) (hcol : ¬ Collinear ℝ (s : Set ℝ²)) :
    3 ≤ (ordinaryLines s).card := by
  by_cases h4 : ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ 4 ≤ (s.filter (· ∈ line[ℝ, a, b])).card
  · obtain ⟨u, _, v, _, _, hu4⟩ := h4
    let L : AffineSubspace ℝ ℝ² := line[ℝ, u, v]
    let A : Finset ℝ² := s.filter (· ∈ L)
    let B : Finset ℝ² := s.filter (· ∉ L)
    have hAB : A.card + B.card = 7 := by
      rw [← hs]
      exact Finset.card_filter_add_card_filter_not (s := s) (p := (· ∈ L))
    have hA4 : 4 ≤ A.card := hu4
    have hBpos : 1 ≤ B.card := by
      have hnsub := not_subset_line_of_not_collinear hcol u v
      push_neg at hnsub
      obtain ⟨x, hx, hxL⟩ := hnsub
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxL⟩⟩
    let bad (b : ℝ²) : Finset ℝ² := (B.erase b).biUnion (fun b' => A.filter (· ∈ line[ℝ, b, b']))
    let good (b : ℝ²) : Finset ℝ² := A \ bad b
    have hbad_le : ∀ b ∈ B, (bad b).card ≤ B.card - 1 := by
      intro b hb
      calc
        (bad b).card ≤ ∑ b' ∈ B.erase b, (A.filter (· ∈ line[ℝ, b, b'])).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _b' ∈ B.erase b, 1 := by
          refine Finset.sum_le_sum fun b' hb' => ?_
          rw [Finset.card_le_one]
          intro a₁ ha₁ a₂ ha₂
          by_contra hne
          have ha₁L := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).2
          have ha₂L := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).2
          have ha₁M := (Finset.mem_filter.mp ha₁).2
          have ha₂M := (Finset.mem_filter.mp ha₂).2
          have hEq1 : line[ℝ, a₁, a₂] = L := affineSpan_pair_eq_of_mem_of_mem_of_ne ha₁L ha₂L hne
          have hEq2 : line[ℝ, a₁, a₂] = line[ℝ, b, b'] :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne ha₁M ha₂M hne
          have hbL : b ∈ L := by
            rw [← hEq1, hEq2]
            exact mem_line_left b b'
          exact (Finset.mem_filter.mp hb).2 hbL
        _ = (B.erase b).card := by simp
        _ = B.card - 1 := Finset.card_erase_of_mem hb
    have hgood_ge : ∀ b ∈ B, A.card - (B.card - 1) ≤ (good b).card := by
      intro b hb
      have hsub : A.card ≤ (good b).card + (bad b).card := by
        calc
          A.card ≤ (good b ∪ bad b).card := Finset.card_le_card fun x hx => by
            by_cases hx' : x ∈ bad b
            · exact Finset.mem_union_right _ hx'
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
          _ ≤ (good b).card + (bad b).card := Finset.card_union_le _ _
      have := hbad_le b hb
      omega
    have hord_mem : ∀ b ∈ B, ∀ a ∈ good b, line[ℝ, b, a] ∈ ordinaryLines s := by
      intro b hb a ha
      have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
      have ha_nbad : a ∉ bad b := (Finset.mem_sdiff.mp ha).2
      have hbs : b ∈ s := (Finset.mem_filter.mp hb).1
      have hbL : b ∉ L := (Finset.mem_filter.mp hb).2
      have has : a ∈ s := (Finset.mem_filter.mp haA).1
      have haL : a ∈ L := (Finset.mem_filter.mp haA).2
      have hba : b ≠ a := fun h => hbL (h ▸ haL)
      refine mem_ordinaryLines.mpr ⟨⟨b, hbs, a, has, hba, rfl⟩, ?_⟩
      have hfilt : s.filter (· ∈ line[ℝ, b, a]) = {b, a} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxs, hxM⟩
          by_cases hxL : x ∈ L
          · right
            by_contra hxa
            have h1 : line[ℝ, x, a] = L := affineSpan_pair_eq_of_mem_of_mem_of_ne hxL haL hxa
            have h2 : line[ℝ, x, a] = line[ℝ, b, a] :=
              affineSpan_pair_eq_of_mem_of_mem_of_ne hxM (mem_line_right b a) hxa
            exact hbL (by rw [← h1, h2]; exact mem_line_left b a)
          · left
            by_contra hxb
            have hxB : x ∈ B.erase b :=
              Finset.mem_erase.mpr ⟨hxb, Finset.mem_filter.mpr ⟨hxs, hxL⟩⟩
            have hEq : line[ℝ, b, x] = line[ℝ, b, a] :=
              affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_line_left b a) hxM (Ne.symm hxb)
            have ha_bx : a ∈ line[ℝ, b, x] := by
              rw [hEq]
              exact mem_line_right b a
            exact ha_nbad (Finset.mem_biUnion.mpr ⟨x, hxB, Finset.mem_filter.mpr ⟨haA, ha_bx⟩⟩)
        · rintro (h | h)
          · rw [h]; exact ⟨hbs, mem_line_left b a⟩
          · rw [h]; exact ⟨has, mem_line_right b a⟩
      rw [hfilt, Finset.card_pair hba]
    let P : Finset ((_ : ℝ²) × ℝ²) := B.sigma good
    have hP_sub : P.image (fun p => line[ℝ, p.1, p.2]) ⊆ ordinaryLines s := by
      intro M hM
      obtain ⟨⟨b, a⟩, hp, rfl⟩ := Finset.mem_image.mp hM
      rw [Finset.mem_sigma] at hp
      exact hord_mem b hp.1 a hp.2
    have hP_inj : Set.InjOn (fun p : (_ : ℝ²) × ℝ² => line[ℝ, p.1, p.2]) (P : Set ((_ : ℝ²) × ℝ²)) := by
      intro p hp q hq hEq
      dsimp only at hEq
      rw [Finset.mem_coe, Finset.mem_sigma] at hp hq
      have hp1L : p.1 ∉ L := (Finset.mem_filter.mp hp.1).2
      have hp2L : p.2 ∈ L := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp.2).1).2
      have hq1s : q.1 ∈ s := (Finset.mem_filter.mp hq.1).1
      have hq1L : q.1 ∉ L := (Finset.mem_filter.mp hq.1).2
      have hq2A : q.2 ∈ A := (Finset.mem_sdiff.mp hq.2).1
      have hq2s : q.2 ∈ s := (Finset.mem_filter.mp hq2A).1
      have hq2L : q.2 ∈ L := (Finset.mem_filter.mp hq2A).2
      have hord_p := hord_mem p.1 hp.1 p.2 hp.2
      have hfilt_p : ∀ x ∈ s, x ∈ line[ℝ, p.1, p.2] → x = p.1 ∨ x = p.2 := by
        intro x hxs hxM
        have hxB_or : x ∈ L ∨ x ∉ L := em (x ∈ L)
        rcases hxB_or with hxL | hxL
        · right
          by_contra hxp2
          have h1 : line[ℝ, x, p.2] = L := affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hp2L hxp2
          have h2 : line[ℝ, x, p.2] = line[ℝ, p.1, p.2] :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne hxM (mem_line_right p.1 p.2) hxp2
          exact hp1L (by rw [← h1, h2]; exact mem_line_left p.1 p.2)
        · left
          by_contra hxp1
          have hxB : x ∈ B.erase p.1 :=
            Finset.mem_erase.mpr ⟨hxp1, Finset.mem_filter.mpr ⟨hxs, hxL⟩⟩
          have h1 : line[ℝ, p.1, x] = line[ℝ, p.1, p.2] :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_line_left p.1 p.2) hxM (Ne.symm hxp1)
          have hp2_bx : p.2 ∈ line[ℝ, p.1, x] := by
            rw [h1]
            exact mem_line_right p.1 p.2
          exact (Finset.mem_sdiff.mp hp.2).2
            (Finset.mem_biUnion.mpr ⟨x, hxB, Finset.mem_filter.mpr
              ⟨(Finset.mem_sdiff.mp hp.2).1, hp2_bx⟩⟩)
      have hq1_mem : q.1 ∈ line[ℝ, p.1, p.2] := by
        rw [hEq]
        exact mem_line_left q.1 q.2
      have hq2_mem : q.2 ∈ line[ℝ, p.1, p.2] := by
        rw [hEq]
        exact mem_line_right q.1 q.2
      have h1 : q.1 = p.1 := by
        rcases hfilt_p q.1 hq1s hq1_mem with h | h
        · exact h
        · exact absurd (h ▸ hp2L) hq1L
      have h2 : q.2 = p.2 := by
        rcases hfilt_p q.2 hq2s hq2_mem with h | h
        · exact absurd (h ▸ hq2L) hp1L
        · exact h
      cases p; cases q
      dsimp at h1 h2
      rw [h1, h2]
    calc
      3 ≤ B.card * (A.card - (B.card - 1)) := by
        set k := B.card
        change 3 ≤ k * (A.card - (k - 1))
        have hk1 : 1 ≤ k := hBpos
        have hk3 : k ≤ 3 := by omega
        interval_cases k <;> omega
      _ = ∑ _b ∈ B, (A.card - (B.card - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ b ∈ B, (good b).card := Finset.sum_le_sum hgood_ge
      _ = P.card := by rw [Finset.card_sigma]
      _ = (P.image (fun p => line[ℝ, p.1, p.2])).card := by rw [Finset.card_image_of_injOn hP_inj]
      _ ≤ (ordinaryLines s).card := Finset.card_le_card hP_sub
  · let lines : Finset (AffineSubspace ℝ ℝ²) := s.offDiag.image (fun p => line[ℝ, p.1, p.2])
    have hord_sub : ordinaryLines s ⊆ lines := by
      intro L hL
      obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := mem_ordinaryLines.mp hL
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
    have hfiber : ∀ L ∈ lines,
        (s.offDiag.filter (fun p => line[ℝ, p.1, p.2] = L)).card =
          (s.filter (· ∈ L)).card * (s.filter (· ∈ L)).card - (s.filter (· ∈ L)).card := by
      intro L hL
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hL
      dsimp only at *
      obtain ⟨_, _, hne⟩ := Finset.mem_offDiag.mp hab
      have hfilt : s.offDiag.filter (fun p => line[ℝ, p.1, p.2] = line[ℝ, a, b]) =
          (s.filter (· ∈ line[ℝ, a, b])).offDiag := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag]
        constructor
        · rintro ⟨⟨hx, hy, hxy⟩, hEq⟩
          refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩, hxy⟩
          · rw [← hEq]; exact mem_line_left x y
          · rw [← hEq]; exact mem_line_right x y
        · rintro ⟨⟨hx, hxL⟩, ⟨hy, hyL⟩, hxy⟩
          exact ⟨⟨hx, hy, hxy⟩, affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hxy⟩
      rw [hfilt, Finset.offDiag_card]
    have hcard_bounds : ∀ L ∈ lines,
        2 ≤ (s.filter (· ∈ L)).card ∧ (s.filter (· ∈ L)).card ≤ 3 := by
      intro L hL
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hL
      dsimp only at *
      obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
      constructor
      · have ha' : a ∈ s := ha
        have hb' : b ∈ s := hb
        have hne' : a ≠ b := hne
        have ha_mem : a ∈ s.filter (· ∈ line[ℝ, a, b]) := by
          rw [Finset.mem_filter]
          exact ⟨ha', mem_line_left a b⟩
        have hb_mem : b ∈ s.filter (· ∈ line[ℝ, a, b]) := by
          rw [Finset.mem_filter]
          exact ⟨hb', mem_line_right a b⟩
        have hsub : ({a, b} : Finset ℝ²) ⊆ s.filter (· ∈ line[ℝ, a, b]) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ha_mem
          · rcases Finset.mem_singleton.mp hx with rfl
            exact hb_mem
        exact (Finset.card_pair hne').symm.trans_le (Finset.card_le_card hsub)
      · by_contra! hgt
        exact h4 ⟨a, ha, b, hb, hne, hgt⟩
    have hsum_eq :
        42 = 2 * (ordinaryLines s).card + 6 * (lines \ ordinaryLines s).card := by
      have h42 : s.offDiag.card = 42 := by
        rw [Finset.offDiag_card, hs]
      rw [← h42]
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p => line[ℝ, p.1, p.2]) (t := lines)
        (fun p hp => Finset.mem_image_of_mem _ hp)]
      have hsplit : lines = ordinaryLines s ∪ (lines \ ordinaryLines s) :=
        (Finset.union_sdiff_of_subset hord_sub).symm
      conv_lhs => rw [hsplit]
      rw [Finset.sum_union (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)]
      have hs1 : ∑ L ∈ ordinaryLines s, (s.offDiag.filter (fun p => line[ℝ, p.1, p.2] = L)).card =
          2 * (ordinaryLines s).card := by
        calc
          ∑ L ∈ ordinaryLines s, (s.offDiag.filter (fun p => line[ℝ, p.1, p.2] = L)).card
              = ∑ _L ∈ ordinaryLines s, 2 := by
                refine Finset.sum_congr rfl fun L hL => ?_
                rw [hfiber L (hord_sub hL)]
                have hc : (s.filter (· ∈ L)).card = 2 := (mem_ordinaryLines.mp hL).2
                rw [hc]
          _ = 2 * (ordinaryLines s).card := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hs2 : ∑ L ∈ lines \ ordinaryLines s,
            (s.offDiag.filter (fun p => line[ℝ, p.1, p.2] = L)).card =
          6 * (lines \ ordinaryLines s).card := by
        calc
          ∑ L ∈ lines \ ordinaryLines s,
              (s.offDiag.filter (fun p => line[ℝ, p.1, p.2] = L)).card
              = ∑ _L ∈ lines \ ordinaryLines s, 6 := by
                refine Finset.sum_congr rfl fun L hL => ?_
                have hLlines := (Finset.mem_sdiff.mp hL).1
                have hLnord := (Finset.mem_sdiff.mp hL).2
                rw [hfiber L hLlines]
                obtain ⟨hge2, hle3⟩ := hcard_bounds L hLlines
                have hne2 : (s.filter (· ∈ L)).card ≠ 2 := by
                  intro hc2
                  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hLlines
                  dsimp only at *
                  obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
                  exact hLnord (mem_ordinaryLines.mpr ⟨⟨a, ha, b, hb, hne, rfl⟩, hc2⟩)
                have hc3 : (s.filter (· ∈ L)).card = 3 := by omega
                rw [hc3]
          _ = 6 * (lines \ ordinaryLines s).card := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      rw [hs1, hs2]
    have hpos : 1 ≤ (ordinaryLines s).card := (ordinaryLines_nonempty hcol).card_pos
    omega

theorem solution : type_of% @Erdos210.erdos_210.variants.seven := by
  refine Nat.le_antisymm f_seven_le ?_
  exact (le_f_iff (by norm_num)).mpr lower_bound_seven

end Submission
