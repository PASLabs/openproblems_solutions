import FormalConjectures.ErdosProblems.«1009»

namespace Submission

open Finset

def Gs (r : ℕ) : SimpleGraph (Fin (2 * r + 4)) where
  Adj i j := i ≠ j ∧ ¬ (i.val < r ∧ j.val < r) ∧
    ¬ (r ≤ i.val ∧ i.val < 2 * r ∧ r ≤ j.val ∧ j.val < 2 * r)
  symm := by
    first
    | (constructor; intro i j h; obtain ⟨h1, h2, h3⟩ := h; exact ⟨Ne.symm h1, by omega, by omega⟩)
    | (intro i j h; obtain ⟨h1, h2, h3⟩ := h; exact ⟨Ne.symm h1, by omega, by omega⟩)
  loopless := by
    first
    | (constructor; intro i h; exact h.1 rfl)
    | (intro i h; exact h.1 rfl)

instance (r : ℕ) : DecidableRel (Gs r).Adj := fun i j => by
  unfold Gs; infer_instance

lemma cardF (n : ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (univ.filter (fun w : Fin n => q w.val)).card = ((range n).filter q).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.isLt, ha⟩
  · rintro ⟨hx, hq⟩; exact ⟨⟨x, hx⟩, hq, rfl⟩

lemma deg_eq (r : ℕ) (v : Fin (2 * r + 4)) :
    (Gs r).degree v = if v.val < 2 * r then r + 4 else 2 * r + 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  by_cases h1 : v.val < r
  · have : (univ.filter ((Gs r).Adj v)) = univ.filter (fun w : Fin (2 * r + 4) => r ≤ w.val) := by
      apply Finset.filter_congr
      intro w _
      simp only [Gs, ne_eq, ← Fin.val_inj]
      omega
    rw [this, cardF _ (fun x => r ≤ x), if_pos (by omega)]
    have : (range (2 * r + 4)).filter (fun w => r ≤ w) = Ico r (2 * r + 4) := by
      ext x; simp; omega
    rw [this, Nat.card_Ico]; omega
  by_cases h2 : v.val < 2 * r
  · have : (univ.filter ((Gs r).Adj v)) =
        univ.filter (fun w : Fin (2 * r + 4) => w.val < r ∨ 2 * r ≤ w.val) := by
      apply Finset.filter_congr
      intro w _
      simp only [Gs, ne_eq, ← Fin.val_inj]
      omega
    rw [this, cardF _ (fun x => x < r ∨ 2 * r ≤ x), if_pos h2]
    have : (range (2 * r + 4)).filter (fun w => w < r ∨ 2 * r ≤ w) =
        Ico 0 r ∪ Ico (2 * r) (2 * r + 4) := by
      ext x; simp; omega
    rw [this, card_union_of_disjoint, Nat.card_Ico, Nat.card_Ico]
    · omega
    · rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; omega
  · have : (univ.filter ((Gs r).Adj v)) =
        univ.filter (fun w : Fin (2 * r + 4) => w.val ≠ v.val) := by
      apply Finset.filter_congr
      intro w _
      simp only [Gs, ne_eq, ← Fin.val_inj]
      omega
    rw [this, cardF _ (fun x => x ≠ v.val), if_neg h2]
    have : (range (2 * r + 4)).filter (fun w => w ≠ v.val) = (range (2 * r + 4)).erase v.val := by
      ext x; simp; omega
    rw [this, card_erase_of_mem (by simp)]; simp

lemma edges (r : ℕ) : (Gs r).edgeSet.ncard = (2 * r + 4) ^ 2 / 4 + 2 * (2 * r + 4) - 6 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hs := SimpleGraph.sum_degrees_eq_twice_card_edges (Gs r)
  simp only [deg_eq] at hs
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < 2 * r then r + 4 else 2 * r + 3),
    range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (2 * r)) (by omega : 2 * r ≤ 2 * r + 4)] at hs
  rw [sum_congr rfl (fun i hi => if_pos (by simp at hi; omega) :
      ∀ i ∈ Ico 0 (2 * r), (if i < 2 * r then r + 4 else 2 * r + 3) = r + 4),
    sum_congr rfl (fun i hi => if_neg (by simp at hi; omega) :
      ∀ i ∈ Ico (2 * r) (2 * r + 4), (if i < 2 * r then r + 4 else 2 * r + 3) = 2 * r + 3),
    sum_const, sum_const, Nat.card_Ico, Nat.card_Ico, smul_eq_mul, smul_eq_mul] at hs
  have : (2 * r + 4) ^ 2 / 4 = r ^ 2 + 4 * r + 4 := by
    rw [show (2 * r + 4) ^ 2 = 4 * (r ^ 2 + 4 * r + 4) by ring]; omega
  rw [this]
  have h3 : (2 * r - 0) * (r + 4) + (2 * r + 4 - 2 * r) * (2 * r + 3) = 2 * r ^ 2 + 16 * r + 12 := by
    rw [Nat.sub_zero, show 2 * r + 4 - 2 * r = 4 by omega]; ring
  omega

theorem solution : type_of% @Erdos1009.erdos_1009.variants.sauer := by
  intro r hr
  refine ⟨Gs r, edges r, ?_⟩
  intro T hT hP
  classical
  set K : Finset (Fin (2 * r + 4)) := univ.filter (fun w => 2 * r ≤ w.val) with hK
  set L : Finset (Fin (2 * r + 4)) := univ.filter (fun w => w.val < 2 * r) with hL
  have hKc : K.card = 4 := by
    rw [hK, cardF _ (fun x => 2 * r ≤ x)]
    have : (range (2 * r + 4)).filter (fun w => 2 * r ≤ w) = Ico (2 * r) (2 * r + 4) := by
      ext x; simp; omega
    rw [this, Nat.card_Ico]; omega
  have hLc : L.card = 2 * r := by
    rw [hL, cardF _ (fun x => x < 2 * r)]
    have : (range (2 * r + 4)).filter (fun w => w < 2 * r) = range (2 * r) := by
      ext x; simp; omega
    rw [this, card_range]
  -- triangles inside K
  have hA : (T.filter (fun t => t ⊆ K)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    simp only [mem_filter] at ha hb
    have h1 := hP ha.1 hb.1 hab
    have ca := (hT a ha.1).card_eq
    have cb := (hT b hb.1).card_eq
    have hu := card_union_add_card_inter a b
    have : (a ∪ b).card ≤ 4 := (card_le_card (union_subset ha.2 hb.2)).trans hKc.le
    omega
  -- other triangles
  let pr : Finset (Fin (2 * r + 4)) → Finset (Fin (2 * r + 4) × Fin (2 * r + 4)) :=
    fun t => (t ×ˢ t).filter (fun p => p.1.val < 2 * r ∧ 2 * r ≤ p.2.val)
  set T' := T.filter (fun t => ¬ t ⊆ K) with hT'
  have hpr : ∀ t ∈ T', 2 ≤ (pr t).card := by
    intro t ht
    simp only [hT', mem_filter] at ht
    obtain ⟨htT, hnk⟩ := ht
    have hc := hT t htT
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc.card_eq
    have adj : ∀ x ∈ ({a, b, c} : Finset _), ∀ y ∈ ({a, b, c} : Finset _), x ≠ y → (Gs r).Adj x y :=
      fun x hx y hy hxy => hc.1 hx hy hxy
    have e1 := adj a (by simp) b (by simp) hab
    have e2 := adj a (by simp) c (by simp) hac
    have e3 := adj b (by simp) c (by simp) hbc
    simp only [Gs] at e1 e2 e3
    have nk : ¬ (2 * r ≤ a.val ∧ 2 * r ≤ b.val ∧ 2 * r ≤ c.val) := by
      rintro ⟨ha, hb, hc⟩
      apply hnk
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      simp only [hK, mem_filter, mem_univ, true_and]
      rcases hx with rfl | rfl | rfl <;> assumption
    have mem : ∀ x y, x ∈ ({a, b, c} : Finset _) → y ∈ ({a, b, c} : Finset _) →
        x.val < 2 * r → 2 * r ≤ y.val → (x, y) ∈ pr {a, b, c} := by
      intro x y hx hy h1 h2
      simp [pr, hx, hy, h1, h2]
    rcases lt_or_ge a.val (2 * r) with ha | ha <;> rcases lt_or_ge b.val (2 * r) with hb | hb <;>
      rcases lt_or_ge c.val (2 * r) with hc' | hc'
    · have := e1.2; have := e2.2; have := e3.2; omega
    · exact Finset.one_lt_card.mpr ⟨(a, c), mem a c (by simp) (by simp) ha hc',
        (b, c), mem b c (by simp) (by simp) hb hc', by simp [Prod.ext_iff, hab]⟩
    · exact Finset.one_lt_card.mpr ⟨(a, b), mem a b (by simp) (by simp) ha hb,
        (c, b), mem c b (by simp) (by simp) hc' hb, by simp [Prod.ext_iff, hac]⟩
    · exact Finset.one_lt_card.mpr ⟨(a, b), mem a b (by simp) (by simp) ha hb,
        (a, c), mem a c (by simp) (by simp) ha hc', by simp [Prod.ext_iff, hbc]⟩
    · exact Finset.one_lt_card.mpr ⟨(b, a), mem b a (by simp) (by simp) hb ha,
        (c, a), mem c a (by simp) (by simp) hc' ha, by simp [Prod.ext_iff, hbc]⟩
    · exact Finset.one_lt_card.mpr ⟨(b, a), mem b a (by simp) (by simp) hb ha,
        (b, c), mem b c (by simp) (by simp) hb hc', by simp [Prod.ext_iff, hac]⟩
    · exact Finset.one_lt_card.mpr ⟨(c, a), mem c a (by simp) (by simp) hc' ha,
        (c, b), mem c b (by simp) (by simp) hc' hb, by simp [Prod.ext_iff, hab]⟩
    · exact absurd ⟨ha, hb, hc'⟩ nk
  have hdisj : (T' : Set _).PairwiseDisjoint pr := by
    intro t1 h1 t2 h2 hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [pr, mem_filter, mem_product] at hp1 hp2
    have hP' := hP (mem_filter.mp (mem_coe.mp h1)).1 (mem_filter.mp (mem_coe.mp h2)).1 hne
    have hsub : ({p.1, p.2} : Finset _) ⊆ t1 ∩ t2 := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨hp1.1.1, hp2.1.1⟩
      · exact mem_inter.mpr ⟨hp1.1.2, hp2.1.2⟩
    have hne' : p.1 ≠ p.2 := fun h => by
      have := hp1.2.1; have := hp1.2.2; rw [h] at *; omega
    have := card_le_card hsub
    rw [card_pair hne'] at this
    omega
  have hsub : T'.biUnion pr ⊆ L ×ˢ K := by
    intro p hp
    simp only [mem_biUnion, pr, mem_filter] at hp
    obtain ⟨t, _, _, h1, h2⟩ := hp
    simp [hL, hK, h1, h2]
  have hcard := card_le_card hsub
  rw [card_biUnion hdisj, card_product, hLc, hKc] at hcard
  have hsum : T'.card * 2 ≤ ∑ t ∈ T', (pr t).card := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum hpr
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun t => t ⊆ K)
  rw [← hT'] at hsplit
  omega

end Submission
