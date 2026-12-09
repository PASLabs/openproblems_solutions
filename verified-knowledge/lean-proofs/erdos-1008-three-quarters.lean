import FormalConjectures.ErdosProblems.«1008»

namespace Submission

open SimpleGraph

lemma c4_of (m n : ℕ) (H : SimpleGraph (Fin n ⊕ Fin m)) (a c : Fin n) (b d : Fin m)
    (hac : a ≠ c) (hbd : b ≠ d)
    (h1 : H.Adj (Sum.inl a) (Sum.inr b)) (h2 : H.Adj (Sum.inl c) (Sum.inr b))
    (h3 : H.Adj (Sum.inl a) (Sum.inr d)) (h4 : H.Adj (Sum.inl c) (Sum.inr d)) :
    cycleGraph 4 ⊑ H := by
  let f : Fin 4 → Fin n ⊕ Fin m := ![Sum.inl a, Sum.inr b, Sum.inl c, Sum.inr d]
  have key : ∀ i j : Fin 4, (i - j = 1 ∨ j - i = 1) →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
    decide
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j hij
    rw [cycleGraph_adj] at hij
    rcases key i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact h1.symm
    · exact h2.symm
    · exact h2
    · exact h4
    · exact h4.symm
    · exact h3.symm
    · exact h3
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (simp [f, hac, hbd, hac.symm, hbd.symm] at h)

lemma k_le (k : ℕ) : k ≤ 1 + k.choose 2 := by
  cases k with
  | zero => simp
  | succ k =>
    have := Nat.choose_succ_succ k 1
    simp at this
    omega

theorem folk (n : ℕ) :
    ((completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3) ∧
      ∀ H ≤ completeBipartiteGraph (Fin n) (Fin (n ^ 2)),
        n ^ 2 + n.choose 2 < H.edgeSet.ncard → cycleGraph 4 ⊑ H := by
  constructor
  · rw [Set.ncard_def, encard_edgeSet_completeBipartiteGraph]
    simp
    rw [← Nat.cast_pow, ENat.toNat_coe]
    ring
  · intro H hH hlt
    classical
    by_contra hno
    let N : Fin (n ^ 2) → Finset (Fin n) := fun b =>
      Finset.univ.filter (fun a => H.Adj (Sum.inl a) (Sum.inr b))
    have hE : H.edgeSet.ncard ≤ ∑ b, (N b).card := by
      let P : Finset (Fin (n ^ 2) × Fin n) :=
        Finset.univ.filter (fun p => H.Adj (Sum.inl p.2) (Sum.inr p.1))
      have hsub : H.edgeSet ⊆
          Set.image (fun p : Fin (n ^ 2) × Fin n => s(Sum.inl p.2, Sum.inr p.1)) (P : Set (Fin (n ^ 2) × Fin n)) := by
        intro e he
        induction e using Sym2.ind with
        | h u v =>
          rw [SimpleGraph.mem_edgeSet] at he
          have hk := hH he
          rcases u with a | b <;> rcases v with c | d
          · simp at hk
          · exact ⟨(d, a), by simpa [P] using he, rfl⟩
          · exact ⟨(b, c), by simpa [P] using he.symm, Sym2.eq_swap⟩
          · simp at hk
      calc H.edgeSet.ncard
          ≤ (Set.image (fun p : Fin (n ^ 2) × Fin n => s(Sum.inl p.2, Sum.inr p.1))
              (P : Set (Fin (n ^ 2) × Fin n))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (P : Set (Fin (n ^ 2) × Fin n)).ncard := Set.ncard_image_le (Set.toFinite _)
        _ = P.card := Set.ncard_coe_finset P
        _ = ∑ b, (N b).card := by
          simp only [P, N, Finset.card_filter]
          rw [Fintype.sum_prod_type]
    have hdisj : ∀ b ∈ (Finset.univ : Finset (Fin (n ^ 2))),
        ∀ d ∈ (Finset.univ : Finset (Fin (n ^ 2))), b ≠ d →
          Disjoint ((N b).powersetCard 2) ((N d).powersetCard 2) := by
      intro b _ d _ hbd
      rw [Finset.disjoint_left]
      intro s hs ht
      rw [Finset.mem_powersetCard] at hs ht
      obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.mp hs.2
      have h1 : a ∈ N b := hs.1 (by simp)
      have h2 : c ∈ N b := hs.1 (by simp)
      have h3 : a ∈ N d := ht.1 (by simp)
      have h4 : c ∈ N d := ht.1 (by simp)
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 h3 h4
      exact hno (c4_of (n ^ 2) n H a c b d hac hbd h1 h2 h3 h4)
    have hpairs : ∑ b, (N b).card.choose 2 ≤ n.choose 2 := by
      calc ∑ b, (N b).card.choose 2 = ∑ b, ((N b).powersetCard 2).card := by
            simp [Finset.card_powersetCard]
        _ = (Finset.univ.biUnion fun b => (N b).powersetCard 2).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
            apply Finset.card_le_card
            intro s hs
            simp only [Finset.mem_biUnion, Finset.mem_powersetCard] at hs ⊢
            obtain ⟨b, _, _, h2⟩ := hs
            exact ⟨Finset.subset_univ _, h2⟩
        _ = n.choose 2 := by simp [Finset.card_powersetCard]
    have hsum : ∑ b, (N b).card ≤ n ^ 2 + n.choose 2 := by
      calc ∑ b, (N b).card ≤ ∑ b : Fin (n ^ 2), (1 + (N b).card.choose 2) :=
            Finset.sum_le_sum (fun b _ => k_le _)
        _ = n ^ 2 + ∑ b, (N b).card.choose 2 := by
            rw [Finset.sum_add_distrib]
            simp
        _ ≤ n ^ 2 + n.choose 2 := by omega
    omega

theorem solution : type_of% @Erdos1008.erdos_1008.variants.three_quarters := by
  rintro ⟨c, hc, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / c)
  have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk
  obtain ⟨H, hHle, hfree, hineq⟩ :=
    h (Fin (k ^ 4) ⊕ Fin ((k ^ 4) ^ 2)) (completeBipartiteGraph (Fin (k ^ 4)) (Fin ((k ^ 4) ^ 2)))
  obtain ⟨hG, hF⟩ := folk (k ^ 4)
  have hH : H.edgeSet.ncard ≤ (k ^ 4) ^ 2 + (k ^ 4).choose 2 := by
    by_contra hlt
    exact hfree (hF H hHle (by omega))
  have hch : (k ^ 4).choose 2 ≤ (k ^ 4) ^ 2 := by
    rw [Nat.choose_two_right]
    calc k ^ 4 * (k ^ 4 - 1) / 2 ≤ k ^ 4 * (k ^ 4 - 1) := Nat.div_le_self _ _
      _ ≤ k ^ 4 * k ^ 4 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (k ^ 4) ^ 2 := (sq _).symm
  have hk8 : (k ^ 4) ^ 2 = k ^ 8 := by ring
  have hH2 : (H.edgeSet.ncard : ℝ) ≤ 2 * (k:ℝ) ^ 8 := by
    have : H.edgeSet.ncard ≤ 2 * k ^ 8 := by omega
    exact_mod_cast this
  rw [hG] at hineq
  have hpow : (((k ^ 4) ^ 3 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = (k:ℝ) ^ 9 := by
    have e1 : (((k ^ 4) ^ 3 : ℕ) : ℝ) = (k:ℝ) ^ (12:ℝ) := by
      rw [show (12:ℝ) = ((12:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      push_cast
      ring
    have e2 : (k:ℝ) ^ (9:ℝ) = (k:ℝ) ^ (9:ℕ) := by
      rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rw [e1, ← Real.rpow_mul hk0.le, ← e2]
    norm_num
  rw [hpow] at hineq
  have hck : 2 < c * k := by
    rw [div_lt_iff₀ hc] at hk
    linarith
  have h8 : (0:ℝ) < (k:ℝ) ^ 8 := pow_pos hk0 8
  have : c * (k:ℝ) ^ 9 = (c * k) * (k:ℝ) ^ 8 := by ring
  nlinarith

end Submission
