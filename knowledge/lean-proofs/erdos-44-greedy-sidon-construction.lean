import FormalConjectures.ErdosProblems.«44»
namespace Submission

def T1 (A : Finset ℕ) : Finset ℕ :=
  A.biUnion fun a => ((A.erase a) ×ˢ (A.erase a)).image fun p => p.1 + p.2 - a

def T2 (A : Finset ℕ) : Finset ℕ :=
  A.biUnion fun b => (A.erase b).image fun c => (b + c) / 2

lemma mem1 {A : Finset ℕ} {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hba : b ≠ a) (hca : c ≠ a) : b + c - a ∈ T1 A := by
  unfold T1
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_erase]
  exact ⟨a, ha, (b, c), ⟨⟨hba, hb⟩, ⟨hca, hc⟩⟩, rfl⟩

lemma mem2 {A : Finset ℕ} {b c : ℕ} (hb : b ∈ A) (hc : c ∈ A) (hcb : c ≠ b) :
    (b + c) / 2 ∈ T2 A := by
  unfold T2
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
  exact ⟨b, hb, c, ⟨hcb, hc⟩, rfl⟩

lemma card1 (A : Finset ℕ) : (T1 A).card ≤ A.card * ((A.card - 1) * (A.card - 1)) := by
  unfold T1
  refine Finset.card_biUnion_le.trans ?_
  calc _ ≤ ∑ a ∈ A, (A.card - 1) * (A.card - 1) := Finset.sum_le_sum fun a ha =>
          Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_erase_of_mem ha])
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

lemma card2 (A : Finset ℕ) : (T2 A).card ≤ A.card * (A.card - 1) := by
  unfold T2
  refine Finset.card_biUnion_le.trans ?_
  calc _ ≤ ∑ b ∈ A, (A.card - 1) := Finset.sum_le_sum fun b hb =>
          Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hb])
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

theorem solution : type_of% @Erdos44.greedy_sidon_construction := by
  classical
  intro N hN
  obtain ⟨A, hAS, hmax⟩ := Finset.exists_max_image
    (((Finset.Icc 1 N).powerset).filter fun B : Finset ℕ => IsSidon (↑B : Set ℕ)) Finset.card
    ⟨∅, by simp [IsSidon]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hAS
  obtain ⟨hsub, hsid⟩ := hAS
  refine ⟨A, hsub, hsid, ?_⟩
  have hcover : Finset.Icc 1 N ⊆ A ∪ (T1 A ∪ T2 A) := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _ hxA
    apply Finset.mem_union_right
    rw [Finset.mem_union]
    have hne : ∀ y ∈ A, y ≠ x := fun y hy h => hxA (h ▸ hy)
    have hns : ¬ IsSidon ((insert x A : Finset ℕ) : Set ℕ) := by
      intro h
      have := hmax (insert x A) (by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset hx hsub, h⟩)
      rw [Finset.card_insert_of_notMem hxA] at this
      omega
    by_contra hgoal
    apply hns
    intro i1 h1 j1 hj1 i2 h2 j2 hj2 hsum
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at h1 hj1 h2 hj2
    replace h1 := h1.imp_right fun h => And.intro h (hne _ h)
    replace hj1 := hj1.imp_right fun h => And.intro h (hne _ h)
    replace h2 := h2.imp_right fun h => And.intro h (hne _ h)
    replace hj2 := hj2.imp_right fun h => And.intro h (hne _ h)
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases hj1 with hj1 | ⟨hj1, hj1'⟩ <;>
      rcases h2 with h2 | ⟨h2, h2'⟩ <;> rcases hj2 with hj2 | ⟨hj2, hj2'⟩ <;>
      first
      | omega
      | exact hsid i1 h1 j1 hj1 i2 h2 j2 hj2 hsum
      | exact absurd (Or.inl (by rw [show x = j1 + j2 - i2 by omega]; exact mem1 h2 hj1 hj2 (by omega) (by omega))) hgoal
      | exact absurd (Or.inl (by rw [show x = j1 + j2 - i1 by omega]; exact mem1 h1 hj1 hj2 (by omega) (by omega))) hgoal
      | exact absurd (Or.inl (by rw [show x = i1 + i2 - j2 by omega]; exact mem1 hj2 h1 h2 (by omega) (by omega))) hgoal
      | exact absurd (Or.inl (by rw [show x = i1 + i2 - j1 by omega]; exact mem1 hj1 h1 h2 (by omega) (by omega))) hgoal
      | exact absurd (Or.inr (by rw [show x = (j1 + j2) / 2 by omega]; exact mem2 hj1 hj2 (by omega))) hgoal
      | exact absurd (Or.inr (by rw [show x = (i1 + i2) / 2 by omega]; exact mem2 h1 h2 (by omega))) hgoal
  have h0 := Finset.card_le_card hcover
  rw [Nat.card_Icc] at h0
  have h3 := Finset.card_union_le A (T1 A ∪ T2 A)
  have h4 := Finset.card_union_le (T1 A) (T2 A)
  have h5 := card1 A
  have h6 := card2 A
  rcases Nat.eq_zero_or_pos A.card with hk | hk
  · rw [hk] at h5 h6; omega
  obtain ⟨j, hj⟩ : ∃ j, A.card = j + 1 := ⟨A.card - 1, by omega⟩
  rw [hj] at h3 h5 h6 ⊢
  simp only [Nat.add_sub_cancel] at h5 h6
  have hp : (j + 1) + (j + 1) * (j * j) + (j + 1) * j ≤ (j + 1) ^ 3 := by
    have : (j + 1) ^ 3 = (j + 1) + (j + 1) * (j * j) + (j + 1) * j + (j + 1) * j := by ring
    omega
  omega
end Submission
