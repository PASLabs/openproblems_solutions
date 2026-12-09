import FormalConjectures.ErdosProblems.«358»
namespace Submission

lemma gauss (u v : ℕ) (h : u ≤ v) : 2 * ∑ i ∈ Finset.Icc u v, i = (v + 1 - u) * (u + v) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero =>
    simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
    rw [show u + 1 - u = 1 by omega]; ring
  | succ k ih =>
    rw [show u + (k + 1) = (u + k) + 1 by ring, Finset.sum_Icc_succ_top (by omega), mul_add, ih,
      show u + k + 1 + 1 - u = k + 2 by omega, show u + k + 1 - u = k + 1 by omega]
    ring

def g (n d : ℕ) : ℕ × ℕ :=
  if d < 2 * (n / d) then ((2 * (n / d) - d + 1) / 2, (2 * (n / d) + d - 1) / 2)
  else ((d - 2 * (n / d) + 1) / 2, (d + 2 * (n / d) - 1) / 2)

theorem solution : type_of% @Erdos358.f_id := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.divisors_zero, Finset.filter_empty, Finset.card_empty]
    unfold Erdos358.f
    have hinf : (Erdos358.intervalRepresentations id 0).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k + 2, 1)) ?_ ?_
      · intro a b h
        simp only [Prod.mk.injEq] at h
        omega
      · intro k
        refine ⟨by omega, by omega, ?_⟩
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have := hinf.to_subtype
    exact Nat.card_eq_zero_of_infinite
  have hS : Erdos358.intervalRepresentations id n =
      ↑((n.divisors.filter Odd).image (g n)) := by
    ext ⟨u, v⟩
    rw [Finset.coe_image]
    constructor
    · rintro ⟨hu, hv, hsum⟩
      simp only [id] at hsum
      have huv : u ≤ v := by
        by_contra h
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty] at hsum
        omega
      have hg := gauss u v huv
      rw [← hsum] at hg
      rcases Nat.even_or_odd (v - u) with ⟨t, ht⟩ | ⟨t, ht⟩
      · have h1 : v + 1 - u = 2 * t + 1 := by omega
        have h2 : u + v = 2 * (u + t) := by omega
        rw [h1, h2] at hg
        have hn' : n = (2 * t + 1) * (u + t) := by nlinarith
        have hE : n / (2 * t + 1) = u + t := by
          rw [hn']; exact Nat.mul_div_cancel_left _ (by omega)
        refine ⟨2 * t + 1, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨⟨u + t, hn'⟩, hn.ne'⟩, ⟨t, rfl⟩⟩
        · unfold g
          rw [hE]
          split_ifs with h <;> simp only [Prod.mk.injEq] <;> omega
      · have h1 : v + 1 - u = 2 * (t + 1) := by omega
        have h2 : u + v = 2 * u + 2 * t + 1 := by omega
        rw [h1, h2] at hg
        have hn' : n = (2 * u + 2 * t + 1) * (t + 1) := by nlinarith
        have hE : n / (2 * u + 2 * t + 1) = t + 1 := by
          rw [hn']; exact Nat.mul_div_cancel_left _ (by omega)
        refine ⟨2 * u + 2 * t + 1, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨⟨t + 1, hn'⟩, hn.ne'⟩, ⟨u + t, by ring⟩⟩
        · unfold g
          rw [hE]
          split_ifs with h <;> simp only [Prod.mk.injEq] <;> omega
    · rintro ⟨d, hd, hgd⟩
      rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨⟨e, he⟩, -⟩, ⟨t, rfl⟩⟩ := hd
      have hE : n / (2 * t + 1) = e := by
        rw [he]; exact Nat.mul_div_cancel_left _ (by omega)
      have he0 : 0 < e := by
        rcases Nat.eq_zero_or_pos e with h | h
        · rw [h, Nat.mul_zero] at he; omega
        · exact h
      unfold g at hgd
      rw [hE] at hgd
      have hm : (2 * t + 1) * (2 * e) = 2 * n := by rw [he]; ring
      split_ifs at hgd with h
      · simp only [Prod.mk.injEq] at hgd
        obtain ⟨rfl, rfl⟩ := hgd
        refine ⟨by omega, by omega, ?_⟩
        have hg := gauss _ _ (show (2 * e - (2 * t + 1) + 1) / 2 ≤ (2 * e + (2 * t + 1) - 1) / 2 by omega)
        rw [show (2 * e + (2 * t + 1) - 1) / 2 + 1 - (2 * e - (2 * t + 1) + 1) / 2 = 2 * t + 1 by omega,
          show (2 * e - (2 * t + 1) + 1) / 2 + (2 * e + (2 * t + 1) - 1) / 2 = 2 * e by omega,
          hm] at hg
        simp only [id]
        omega
      · simp only [Prod.mk.injEq] at hgd
        obtain ⟨rfl, rfl⟩ := hgd
        refine ⟨by omega, by omega, ?_⟩
        have hg := gauss _ _ (show (2 * t + 1 - 2 * e + 1) / 2 ≤ (2 * t + 1 + 2 * e - 1) / 2 by omega)
        rw [show (2 * t + 1 + 2 * e - 1) / 2 + 1 - (2 * t + 1 - 2 * e + 1) / 2 = 2 * e by omega,
          show (2 * t + 1 - 2 * e + 1) / 2 + (2 * t + 1 + 2 * e - 1) / 2 = 2 * t + 1 by omega,
          show 2 * e * (2 * t + 1) = 2 * n by rw [← hm]; ring] at hg
        simp only [id]
        omega
  unfold Erdos358.f
  rw [hS, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  intro d1 hd1 d2 hd2 h
  rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
  obtain ⟨⟨⟨e1, he1⟩, -⟩, ⟨t1, rfl⟩⟩ := hd1
  obtain ⟨⟨⟨e2, he2⟩, -⟩, ⟨t2, rfl⟩⟩ := hd2
  have hE1 : n / (2 * t1 + 1) = e1 := by
    rw [he1]; exact Nat.mul_div_cancel_left _ (by omega)
  have hE2 : n / (2 * t2 + 1) = e2 := by
    rw [he2]; exact Nat.mul_div_cancel_left _ (by omega)
  have he1' : 0 < e1 := by
    rcases Nat.eq_zero_or_pos e1 with h | h
    · rw [h, Nat.mul_zero] at he1; omega
    · exact h
  have he2' : 0 < e2 := by
    rcases Nat.eq_zero_or_pos e2 with h | h
    · rw [h, Nat.mul_zero] at he2; omega
    · exact h
  unfold g at h
  rw [hE1, hE2] at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
end Submission
