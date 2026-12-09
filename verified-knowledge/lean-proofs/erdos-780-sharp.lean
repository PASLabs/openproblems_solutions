import FormalConjectures.ErdosProblems.«780»
namespace Submission
open Finset
theorem solution : type_of% @Erdos780.erdos_780.variants.sharp := by
  intro k r t hk hr ht
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk0 : k = 1 := by omega
    subst hk0
    refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    rintro ⟨i, e, -, -⟩
    obtain ⟨s, hs⟩ := e ⟨0, by omega⟩
    have := s.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  · set n := k * r - 1 + (t - 1) * (k - 1) with hn
    set B := (t - 1) * (k - 1) with hB
    have hne : ∀ e : {e : Finset (Fin n) // e.card = r}, e.1.Nonempty :=
      fun e => Finset.card_pos.mp (by rw [e.2]; omega)
    let m : {e : Finset (Fin n) // e.card = r} → ℕ := fun e => (e.1.min' (hne e)).val
    have hcol : ∀ e, (if m e < B then m e / (k - 1) else t - 1) < t := by
      intro e
      split_ifs with h
      · have : m e / (k - 1) < t - 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [hB] at h; linarith
        omega
      · omega
    refine ⟨fun e => ⟨if m e < B then m e / (k - 1) else t - 1, hcol e⟩, ?_⟩
    rintro ⟨i, e, hc, hdisj⟩
    have hci : ∀ j, (if m (e j) < B then m (e j) / (k - 1) else t - 1) = i.val :=
      fun j => congrArg Fin.val (hc j)
    have hinj : ∀ a b, m (e a) = m (e b) → a = b := by
      intro a b hab
      by_contra hne2
      have hd := hdisj hne2
      have ha := (e a).1.min'_mem (hne (e a))
      have hb := (e b).1.min'_mem (hne (e b))
      have : (e a).1.min' (hne (e a)) = (e b).1.min' (hne (e b)) := Fin.ext hab
      rw [this] at ha
      exact Finset.disjoint_left.mp hd ha hb
    by_cases hi : i.val < t - 1
    · have hsub : ∀ j, m (e j) ∈ Finset.Ico (i.val * (k - 1)) ((i.val + 1) * (k - 1)) := by
        intro j
        have h := hci j
        split_ifs at h with h1
        · rw [Finset.mem_Ico]
          constructor
          · rw [← h]; exact Nat.div_mul_le_self _ _
          · rw [← h, add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
        · omega
      have := Finset.card_le_card_of_injOn (fun j : Fin k => m (e j)) (s := Finset.univ)
        (fun j _ => hsub j) (fun a _ b _ h => hinj a b h)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.card_Ico] at this
      rw [show (i.val + 1) * (k - 1) - i.val * (k - 1) = k - 1 by rw [add_mul, one_mul]; omega] at this
      omega
    · have hge : ∀ j, B ≤ m (e j) := by
        intro j
        have h := hci j
        split_ifs at h with h1
        · exfalso
          have : m (e j) / (k - 1) < t - 1 := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [hB] at h1; linarith
          omega
        · omega
      let U := Finset.univ.biUnion (fun j : Fin k => (e j).1)
      have hU : U.card = k * r := by
        rw [Finset.card_biUnion (fun a _ b _ hab => hdisj hab)]
        simp [(e _).2]
      have hsub : ∀ x ∈ U, x.val ∈ Finset.Ico B n := by
        intro x hx
        obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
        rw [Finset.mem_Ico]
        exact ⟨(hge j).trans (Finset.min'_le _ _ hj), x.isLt⟩
      have := Finset.card_le_card_of_injOn (fun x : Fin n => x.val) hsub
        (fun a _ b _ h => Fin.ext h)
      rw [hU, Nat.card_Ico] at this
      have hkr : 1 ≤ k * r := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
end Submission
