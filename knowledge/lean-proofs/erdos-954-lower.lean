import FormalConjectures.ErdosProblems.«954»
namespace Submission
open Erdos954

lemma aux_succ (k i : ℕ) (h : i ≠ k + 2) : rosenAux (k + 1) i = rosenAux k i := by
  simp [rosenAux, h]

lemma aux_top (k : ℕ) :
    rosenAux (k + 1) (k + 2) = sInf {n | pairCount (rosenAux k) (k + 1) n < n} := by
  simp [rosenAux]

lemma aux_mono (k i : ℕ) (hi : i ≤ k + 1) : ∀ j, rosenAux (k + j) i = rosenAux k i := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [← ih, show k + (j + 1) = (k + j) + 1 by ring, aux_succ _ _ (by omega)]

lemma hR (k i : ℕ) (hi : i ≤ k + 1) : rosenAux k i = rosen i := by
  show rosenAux k i = rosenAux i i
  rcases Nat.lt_or_ge i (k + 1) with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, k = i + j := ⟨k - i, by omega⟩
    exact aux_mono i i (by omega) j
  · have : i = k + 1 := by omega
    subst this
    exact (aux_succ k (k + 1) (by omega)).symm

lemma pc_eq (k n : ℕ) : pairCount (rosenAux k) (k + 1) n = pairCount rosen (k + 1) n := by
  unfold pairCount
  congr 1
  apply Finset.filter_congr
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range] at hp
  rw [hR k p.1 (by omega), hR k p.2 (by omega)]

lemma rosen_succ2 (k : ℕ) : rosen (k + 2) = sInf {n | pairCount rosen (k + 1) n < n} := by
  show rosenAux (k + 2) (k + 2) = _
  rw [aux_succ (k + 1) (k + 2) (by omega), aux_top]
  simp_rw [pc_eq]

lemma pc_mono {a : ℕ → ℕ} {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    pairCount a m n ≤ pairCount a m' n' := by
  unfold pairCount
  apply Finset.card_le_card
  intro p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma nonempty (k : ℕ) : ((k + 2) * (k + 2) + 1) ∈ {n | pairCount rosen (k + 1) n < n} := by
  show pairCount rosen (k + 1) _ < _
  unfold pairCount
  refine lt_of_le_of_lt (Finset.card_filter_le _ _) ?_
  rw [Finset.card_product, Finset.card_range]
  show (k + 2) * (k + 2) < _
  omega

lemma notmem (k n : ℕ) (h : n < rosen (k + 2)) : n ≤ pairCount rosen (k + 1) n := by
  rw [rosen_succ2] at h
  exact not_lt.1 (Nat.notMem_of_lt_sInf (s := {n | pairCount rosen (k + 1) n < n}) h)

lemma Q (k n : ℕ) (hn : n ≤ rosen (k + 1)) : n ≤ pairCount rosen (k + 1) n := by
  cases k with
  | zero =>
    have h1 : rosen (0 + 1) = 1 := Erdos954.rosen_one
    rcases Nat.lt_or_ge n 1 with h | h
    · omega
    have : n = 1 := by omega
    subst this
    unfold pairCount
    apply Finset.card_pos.2
    refine ⟨(0, 1), ?_⟩
    simp [h1, Erdos954.rosen_zero]
  | succ k =>
    rw [show k + 1 + 1 = k + 2 from rfl] at *
    rcases hn.lt_or_eq with h | h
    · exact le_trans (notmem k n h) (pc_mono (by omega) le_rfl)
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · omega
      have h2 := notmem k (n - 1) (by omega)
      have : pairCount rosen (k + 1) (n - 1) + 1 ≤ pairCount rosen (k + 2) n := by
        unfold pairCount
        rw [← Finset.card_insert_of_notMem (a := (0, k + 2)) (by simp)]
        apply Finset.card_le_card
        intro p hp
        rw [Finset.mem_insert] at hp
        rcases hp with rfl | hp
        · simp [Erdos954.rosen_zero, h]
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
          omega
      omega

lemma strict (k : ℕ) : rosen (k + 1) < rosen (k + 2) := by
  rw [rosen_succ2]
  by_contra hc
  push_neg at hc
  have hm := Nat.sInf_mem ⟨_, nonempty k⟩
  exact absurd (Q k _ hc) (not_le.2 hm)

lemma ge (k : ℕ) : k + 1 ≤ rosen (k + 1) := by
  induction k with
  | zero => rw [Erdos954.rosen_one]
  | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (strict k))

theorem solution : type_of% @Erdos954.erdos_954.variants.lower := by
  intro x
  unfold solutionCount
  rcases x with _ | k
  · exact Nat.zero_le _
  exact notmem k (k + 1) (ge (k + 1))
end Submission
