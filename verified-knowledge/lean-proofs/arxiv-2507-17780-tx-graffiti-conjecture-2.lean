import FormalConjectures.Arxiv.«2507.17780».«2»
namespace Submission
open SimpleGraph Arxiv.«2507.17780»

abbrev edgesL : List (Fin 24 × Fin 24) := [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5), (6, 7), (6, 8), (7, 8), (3, 6), (9, 10), (9, 11), (10, 11), (3, 9), (12, 13), (12, 14), (13, 14), (4, 12), (15, 16), (15, 17), (16, 17), (4, 15), (18, 19), (18, 20), (19, 20), (5, 18), (21, 22), (21, 23), (22, 23), (5, 21)]
abbrev adjB (u v : Fin 24) : Bool := edgesL.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

abbrev H : SimpleGraph (Fin 24) where
  Adj u v := adjB u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (adjB u v = true))

abbrev fortB (L : List (Fin 24)) : Bool :=
  (List.finRange 24).all fun v => L.contains v || L.all fun w => !adjB v w || L.any fun w' => w' != w && adjB v w'

theorem step_sub (T : Finset (Fin 24)) (n : ℕ) : T ⊆ (zeroForcingStep H)^[n] T := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans Finset.subset_union_left

def xm (S : Finset (Fin 24)) (v : Fin 24) : Bool := decide (v ∈ S)

theorem fort_hit (S : Finset (Fin 24)) (hS : IsZeroForcingSet H S) (L : List (Fin 24))
    (hL : fortB L = true) (hne : L ≠ []) : L.any (xm S) = true := by
  by_contra hc
  simp only [Bool.not_eq_true, List.any_eq_false, xm, decide_eq_true_eq] at hc
  have key : ∀ n, ∀ v ∈ L, v ∉ (zeroForcingStep H)^[n] S := by
    intro n
    induction n with
    | zero => exact hc
    | succ n ih =>
      intro w hw hmem
      rw [Function.iterate_succ_apply'] at hmem
      simp only [zeroForcingStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with h | ⟨hwT, v, hvT, hvw, huniq⟩
      · exact ih w hw h
      · simp only [fortB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
          List.contains_iff_mem, List.any_eq_true, Bool.not_eq_true', Bool.and_eq_true,
          bne_iff_ne, ne_eq] at hL
        rcases hL v with hvL | hv
        · exact ih v hvL hvT
        · rcases hv w hw with h0 | ⟨w', hw'L, hw'w, hvw'⟩
          · exact absurd hvw (by simp [h0])
          · exact hw'w (huniq w' (by simpa [adjB] using hvw') (ih w' hw'L))
  have hcl := hS
  unfold IsZeroForcingSet zeroForcingClosure at hcl
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil L hne
  exact key _ v hv (by rw [hcl]; exact Finset.mem_univ v)

theorem card_expand (S : Finset (Fin 24)) :
    S.card = ∑ v : Fin 24, (xm S v).toNat := by
  simp only [xm, Bool.toNat, cond_eq_ite, decide_eq_true_eq]
  rw [Finset.sum_boole]; simp

theorem branchZF : ∀ r z1 a1 b1 z2 a2 b2 : Bool, (a1 || b1) = true → (a2 || b2) = true → (z1 || a1 || z2 || a2) = true → (z1 || a1 || z2 || b2) = true → (z1 || b1 || z2 || a2) = true → (z1 || b1 || z2 || b2) = true →
    3 ≤ r.toNat + z1.toNat + a1.toNat + b1.toNat + z2.toNat + a2.toNat + b2.toNat ∧ 4 ≤ r.toNat + z1.toNat + a1.toNat + b1.toNat + z2.toNat + a2.toNat + b2.toNat + (!(z1 || a1) || !(z1 || b1) || !(z2 || a2) || !(z2 || b2)).toNat := by decide

theorem crossZF : ∀ ci ck p1 p2 p3 p4 q1 q2 q3 q4 : Bool, (ci || ck || p1 || q1) = true → (ci || ck || p1 || q2) = true → (ci || ck || p1 || q3) = true → (ci || ck || p1 || q4) = true → (ci || ck || p2 || q1) = true → (ci || ck || p2 || q2) = true → (ci || ck || p2 || q3) = true → (ci || ck || p2 || q4) = true → (ci || ck || p3 || q1) = true → (ci || ck || p3 || q2) = true → (ci || ck || p3 || q3) = true → (ci || ck || p3 || q4) = true → (ci || ck || p4 || q1) = true → (ci || ck || p4 || q2) = true → (ci || ck || p4 || q3) = true → (ci || ck || p4 || q4) = true →
    (!p1 || !p2 || !p3 || !p4) = true → (!q1 || !q2 || !q3 || !q4) = true → (ci || ck) = true := by
  intro ci ck p1 p2 p3 p4 q1 q2 q3 q4
  cases ci <;> cases ck <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases q1 <;> cases q2 <;> cases q3 <;> cases q4 <;> simp

theorem finalZF : ∀ c0 c1 c2 d0 d1 d2 : Bool, (d0 = true → d1 = true → (c0 || c1) = true) →
    (d0 = true → d2 = true → (c0 || c2) = true) → (d1 = true → d2 = true → (c1 || c2) = true) →
    d0.toNat + d1.toNat + d2.toNat ≤ c0.toNat + c1.toNat + c2.toNat + 1 := by decide

theorem branchI : ∀ r z1 a1 b1 z2 a2 b2 : Bool, (r && z1) = false → (r && z2) = false → (z1 && a1) = false → (z1 && b1) = false → (a1 && b1) = false → (z2 && a2) = false → (z2 && b2) = false → (a2 && b2) = false →
    r.toNat + z1.toNat + a1.toNat + b1.toNat + z2.toNat + a2.toNat + b2.toNat ≤ 3 ∧ r.toNat + z1.toNat + a1.toNat + b1.toNat + z2.toNat + a2.toNat + b2.toNat ≤ 2 + r.toNat := by decide

theorem zf_bound (S : Finset (Fin 24)) (hS : IsZeroForcingSet H S) : 11 ≤ S.card := by
  have hcard := card_expand S
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, add_zero] at hcard
  have h := fun L hL hne => fort_hit S hS L hL hne
  have p0a := h [7, 8] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at p0a
  have p0b := h [10, 11] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at p0b
  have l0_7_10 := h [6, 7, 9, 10] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at l0_7_10
  have l0_7_11 := h [6, 7, 9, 11] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at l0_7_11
  have l0_8_10 := h [6, 8, 9, 10] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at l0_8_10
  have l0_8_11 := h [6, 8, 9, 11] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at l0_8_11
  have hb0 := branchZF (xm S 3) (xm S 6) (xm S 7) (xm S 8) (xm S 9) (xm S 10) (xm S 11) p0a p0b (by simpa only [Bool.or_assoc] using l0_7_10) (by simpa only [Bool.or_assoc] using l0_7_11) (by simpa only [Bool.or_assoc] using l0_8_10) (by simpa only [Bool.or_assoc] using l0_8_11)
  have p1a := h [13, 14] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at p1a
  have p1b := h [16, 17] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at p1b
  have l1_13_16 := h [12, 13, 15, 16] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at l1_13_16
  have l1_13_17 := h [12, 13, 15, 17] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at l1_13_17
  have l1_14_16 := h [12, 14, 15, 16] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at l1_14_16
  have l1_14_17 := h [12, 14, 15, 17] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at l1_14_17
  have hb1 := branchZF (xm S 4) (xm S 12) (xm S 13) (xm S 14) (xm S 15) (xm S 16) (xm S 17) p1a p1b (by simpa only [Bool.or_assoc] using l1_13_16) (by simpa only [Bool.or_assoc] using l1_13_17) (by simpa only [Bool.or_assoc] using l1_14_16) (by simpa only [Bool.or_assoc] using l1_14_17)
  have p2a := h [19, 20] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at p2a
  have p2b := h [22, 23] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at p2b
  have l2_19_22 := h [18, 19, 21, 22] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at l2_19_22
  have l2_19_23 := h [18, 19, 21, 23] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at l2_19_23
  have l2_20_22 := h [18, 20, 21, 22] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at l2_20_22
  have l2_20_23 := h [18, 20, 21, 23] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at l2_20_23
  have hb2 := branchZF (xm S 5) (xm S 18) (xm S 19) (xm S 20) (xm S 21) (xm S 22) (xm S 23) p2a p2b (by simpa only [Bool.or_assoc] using l2_19_22) (by simpa only [Bool.or_assoc] using l2_19_23) (by simpa only [Bool.or_assoc] using l2_20_22) (by simpa only [Bool.or_assoc] using l2_20_23)
  have c01_7_13 := h [0, 1, 6, 7, 12, 13] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_7_13
  have c01_7_14 := h [0, 1, 6, 7, 12, 14] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_7_14
  have c01_7_16 := h [0, 1, 6, 7, 15, 16] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_7_16
  have c01_7_17 := h [0, 1, 6, 7, 15, 17] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_7_17
  have c01_8_13 := h [0, 1, 6, 8, 12, 13] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_8_13
  have c01_8_14 := h [0, 1, 6, 8, 12, 14] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_8_14
  have c01_8_16 := h [0, 1, 6, 8, 15, 16] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_8_16
  have c01_8_17 := h [0, 1, 6, 8, 15, 17] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_8_17
  have c01_10_13 := h [0, 1, 9, 10, 12, 13] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_10_13
  have c01_10_14 := h [0, 1, 9, 10, 12, 14] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_10_14
  have c01_10_16 := h [0, 1, 9, 10, 15, 16] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_10_16
  have c01_10_17 := h [0, 1, 9, 10, 15, 17] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_10_17
  have c01_11_13 := h [0, 1, 9, 11, 12, 13] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_11_13
  have c01_11_14 := h [0, 1, 9, 11, 12, 14] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_11_14
  have c01_11_16 := h [0, 1, 9, 11, 15, 16] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_11_16
  have c01_11_17 := h [0, 1, 9, 11, 15, 17] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c01_11_17
  have hc01 := crossZF (xm S 0) (xm S 1) ((xm S 6) || (xm S 7)) ((xm S 6) || (xm S 8)) ((xm S 9) || (xm S 10)) ((xm S 9) || (xm S 11)) ((xm S 12) || (xm S 13)) ((xm S 12) || (xm S 14)) ((xm S 15) || (xm S 16)) ((xm S 15) || (xm S 17)) (by simpa only [Bool.or_assoc] using c01_7_13) (by simpa only [Bool.or_assoc] using c01_7_14) (by simpa only [Bool.or_assoc] using c01_7_16) (by simpa only [Bool.or_assoc] using c01_7_17) (by simpa only [Bool.or_assoc] using c01_8_13) (by simpa only [Bool.or_assoc] using c01_8_14) (by simpa only [Bool.or_assoc] using c01_8_16) (by simpa only [Bool.or_assoc] using c01_8_17) (by simpa only [Bool.or_assoc] using c01_10_13) (by simpa only [Bool.or_assoc] using c01_10_14) (by simpa only [Bool.or_assoc] using c01_10_16) (by simpa only [Bool.or_assoc] using c01_10_17) (by simpa only [Bool.or_assoc] using c01_11_13) (by simpa only [Bool.or_assoc] using c01_11_14) (by simpa only [Bool.or_assoc] using c01_11_16) (by simpa only [Bool.or_assoc] using c01_11_17)
  have c02_7_19 := h [0, 2, 6, 7, 18, 19] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_7_19
  have c02_7_20 := h [0, 2, 6, 7, 18, 20] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_7_20
  have c02_7_22 := h [0, 2, 6, 7, 21, 22] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_7_22
  have c02_7_23 := h [0, 2, 6, 7, 21, 23] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_7_23
  have c02_8_19 := h [0, 2, 6, 8, 18, 19] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_8_19
  have c02_8_20 := h [0, 2, 6, 8, 18, 20] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_8_20
  have c02_8_22 := h [0, 2, 6, 8, 21, 22] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_8_22
  have c02_8_23 := h [0, 2, 6, 8, 21, 23] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_8_23
  have c02_10_19 := h [0, 2, 9, 10, 18, 19] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_10_19
  have c02_10_20 := h [0, 2, 9, 10, 18, 20] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_10_20
  have c02_10_22 := h [0, 2, 9, 10, 21, 22] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_10_22
  have c02_10_23 := h [0, 2, 9, 10, 21, 23] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_10_23
  have c02_11_19 := h [0, 2, 9, 11, 18, 19] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_11_19
  have c02_11_20 := h [0, 2, 9, 11, 18, 20] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_11_20
  have c02_11_22 := h [0, 2, 9, 11, 21, 22] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_11_22
  have c02_11_23 := h [0, 2, 9, 11, 21, 23] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c02_11_23
  have hc02 := crossZF (xm S 0) (xm S 2) ((xm S 6) || (xm S 7)) ((xm S 6) || (xm S 8)) ((xm S 9) || (xm S 10)) ((xm S 9) || (xm S 11)) ((xm S 18) || (xm S 19)) ((xm S 18) || (xm S 20)) ((xm S 21) || (xm S 22)) ((xm S 21) || (xm S 23)) (by simpa only [Bool.or_assoc] using c02_7_19) (by simpa only [Bool.or_assoc] using c02_7_20) (by simpa only [Bool.or_assoc] using c02_7_22) (by simpa only [Bool.or_assoc] using c02_7_23) (by simpa only [Bool.or_assoc] using c02_8_19) (by simpa only [Bool.or_assoc] using c02_8_20) (by simpa only [Bool.or_assoc] using c02_8_22) (by simpa only [Bool.or_assoc] using c02_8_23) (by simpa only [Bool.or_assoc] using c02_10_19) (by simpa only [Bool.or_assoc] using c02_10_20) (by simpa only [Bool.or_assoc] using c02_10_22) (by simpa only [Bool.or_assoc] using c02_10_23) (by simpa only [Bool.or_assoc] using c02_11_19) (by simpa only [Bool.or_assoc] using c02_11_20) (by simpa only [Bool.or_assoc] using c02_11_22) (by simpa only [Bool.or_assoc] using c02_11_23)
  have c12_13_19 := h [1, 2, 12, 13, 18, 19] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_13_19
  have c12_13_20 := h [1, 2, 12, 13, 18, 20] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_13_20
  have c12_13_22 := h [1, 2, 12, 13, 21, 22] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_13_22
  have c12_13_23 := h [1, 2, 12, 13, 21, 23] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_13_23
  have c12_14_19 := h [1, 2, 12, 14, 18, 19] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_14_19
  have c12_14_20 := h [1, 2, 12, 14, 18, 20] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_14_20
  have c12_14_22 := h [1, 2, 12, 14, 21, 22] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_14_22
  have c12_14_23 := h [1, 2, 12, 14, 21, 23] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_14_23
  have c12_16_19 := h [1, 2, 15, 16, 18, 19] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_16_19
  have c12_16_20 := h [1, 2, 15, 16, 18, 20] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_16_20
  have c12_16_22 := h [1, 2, 15, 16, 21, 22] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_16_22
  have c12_16_23 := h [1, 2, 15, 16, 21, 23] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_16_23
  have c12_17_19 := h [1, 2, 15, 17, 18, 19] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_17_19
  have c12_17_20 := h [1, 2, 15, 17, 18, 20] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_17_20
  have c12_17_22 := h [1, 2, 15, 17, 21, 22] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_17_22
  have c12_17_23 := h [1, 2, 15, 17, 21, 23] (by decide) (by simp)
  simp only [List.any_cons, List.any_nil, Bool.or_false] at c12_17_23
  have hc12 := crossZF (xm S 1) (xm S 2) ((xm S 12) || (xm S 13)) ((xm S 12) || (xm S 14)) ((xm S 15) || (xm S 16)) ((xm S 15) || (xm S 17)) ((xm S 18) || (xm S 19)) ((xm S 18) || (xm S 20)) ((xm S 21) || (xm S 22)) ((xm S 21) || (xm S 23)) (by simpa only [Bool.or_assoc] using c12_13_19) (by simpa only [Bool.or_assoc] using c12_13_20) (by simpa only [Bool.or_assoc] using c12_13_22) (by simpa only [Bool.or_assoc] using c12_13_23) (by simpa only [Bool.or_assoc] using c12_14_19) (by simpa only [Bool.or_assoc] using c12_14_20) (by simpa only [Bool.or_assoc] using c12_14_22) (by simpa only [Bool.or_assoc] using c12_14_23) (by simpa only [Bool.or_assoc] using c12_16_19) (by simpa only [Bool.or_assoc] using c12_16_20) (by simpa only [Bool.or_assoc] using c12_16_22) (by simpa only [Bool.or_assoc] using c12_16_23) (by simpa only [Bool.or_assoc] using c12_17_19) (by simpa only [Bool.or_assoc] using c12_17_20) (by simpa only [Bool.or_assoc] using c12_17_22) (by simpa only [Bool.or_assoc] using c12_17_23)
  have hf := finalZF (xm S 0) (xm S 1) (xm S 2) (!((xm S 6) || (xm S 7)) || !((xm S 6) || (xm S 8)) || !((xm S 9) || (xm S 10)) || !((xm S 9) || (xm S 11))) (!((xm S 12) || (xm S 13)) || !((xm S 12) || (xm S 14)) || !((xm S 15) || (xm S 16)) || !((xm S 15) || (xm S 17))) (!((xm S 18) || (xm S 19)) || !((xm S 18) || (xm S 20)) || !((xm S 21) || (xm S 22)) || !((xm S 21) || (xm S 23))) hc01 hc02 hc12
  omega

theorem triI : ∀ c0 c1 c2 r0 r1 r2 : Bool, (c0 && c1) = false → (c0 && c2) = false → (c1 && c2) = false →
    (c0 && r0) = false → (c1 && r1) = false → (c2 && r2) = false →
    c0.toNat + c1.toNat + c2.toNat ≤ 1 ∧ c0.toNat + r0.toNat ≤ 1 ∧ c1.toNat + r1.toNat ≤ 1 ∧ c2.toNat + r2.toNat ≤ 1 := by decide

theorem edge_false (S : Finset (Fin 24)) (hs : H.IsIndepSet (S : Set (Fin 24))) (u v : Fin 24)
    (h : adjB u v = true) : (xm S u && xm S v) = false := by
  by_contra hc
  simp only [xm, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hs (Finset.mem_coe.2 hc.1) (Finset.mem_coe.2 hc.2) (H.ne_of_adj h) h

theorem indep_bound (S : Finset (Fin 24)) (hs : H.IsIndepSet (S : Set (Fin 24))) : S.card ≤ 9 := by
  have hcard := card_expand S
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, add_zero] at hcard
  have e := edge_false S hs
  have ib0 := branchI (xm S 3) (xm S 6) (xm S 7) (xm S 8) (xm S 9) (xm S 10) (xm S 11) (e 3 6 (by decide)) (e 3 9 (by decide)) (e 6 7 (by decide)) (e 6 8 (by decide)) (e 7 8 (by decide)) (e 9 10 (by decide)) (e 9 11 (by decide)) (e 10 11 (by decide))
  have ib1 := branchI (xm S 4) (xm S 12) (xm S 13) (xm S 14) (xm S 15) (xm S 16) (xm S 17) (e 4 12 (by decide)) (e 4 15 (by decide)) (e 12 13 (by decide)) (e 12 14 (by decide)) (e 13 14 (by decide)) (e 15 16 (by decide)) (e 15 17 (by decide)) (e 16 17 (by decide))
  have ib2 := branchI (xm S 5) (xm S 18) (xm S 19) (xm S 20) (xm S 21) (xm S 22) (xm S 23) (e 5 18 (by decide)) (e 5 21 (by decide)) (e 18 19 (by decide)) (e 18 20 (by decide)) (e 19 20 (by decide)) (e 21 22 (by decide)) (e 21 23 (by decide)) (e 22 23 (by decide))
  have it := triI (xm S 0) (xm S 1) (xm S 2) (xm S 3) (xm S 4) (xm S 5) (e 0 1 (by decide)) (e 0 2 (by decide)) (e 1 2 (by decide)) (e 0 3 (by decide)) (e 1 4 (by decide)) (e 2 5 (by decide))
  omega

abbrev parL : List (Fin 24) := [0, 0, 0, 0, 1, 2, 3, 6, 6, 3, 9, 9, 4, 12, 12, 4, 15, 15, 5, 18, 18, 5, 21, 21]
abbrev depL : List ℕ := [0, 1, 1, 1, 2, 2, 2, 3, 3, 2, 3, 3, 3, 4, 4, 3, 4, 4, 3, 4, 4, 3, 4, 4]
abbrev par (v : Fin 24) : Fin 24 := parL.getD v.val 0
abbrev dep (v : Fin 24) : ℕ := depL.getD v.val 0

theorem par_ok : ∀ v : Fin 24, v = 0 ∨ (adjB (par v) v = true ∧ dep (par v) < dep v) := by decide

theorem reach : ∀ n, ∀ v : Fin 24, dep v ≤ n → H.Reachable 0 v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    rcases par_ok v with h | ⟨_, h⟩
    · subst h; rfl
    · omega
  | succ n ih =>
    intro v hv
    rcases par_ok v with h | ⟨ha, h⟩
    · subst h; rfl
    · exact (ih (par v) (by omega)).trans (SimpleGraph.Adj.reachable (G := H) ha)

theorem conn : H.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨0, fun v => reach _ v le_rfl⟩

theorem deg : H.maxDegree ≤ 3 := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  revert v
  decide

theorem zf_ge : 11 ≤ zeroForcingNumber H := by
  unfold zeroForcingNumber
  refine le_csInf ⟨24, ?_⟩ ?_
  · exact ⟨Finset.univ, by simp, Finset.univ_subset_iff.1 (step_sub _ _)⟩
  rintro k ⟨S, rfl, hS⟩
  exact zf_bound S hS

theorem indep_le : H.indepNum ≤ 9 := by
  obtain ⟨s, hs⟩ := H.exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  exact indep_bound s hs.isIndepSet

theorem solution : type_of% @Arxiv.«2507.17780».tx_graffiti_conjecture_2 := by
  intro h
  have h1 := h (Fin 24) H conn deg (fun _ => by simp)
  have h2 := zf_ge
  have h3 := indep_le
  omega

end Submission
