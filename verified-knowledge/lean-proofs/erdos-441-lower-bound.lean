import FormalConjectures.ErdosProblems.«441»
namespace Submission
theorem solution : type_of% @Erdos441.erdos_441.variants.lower_bound := by
  refine ⟨3 / 2, fun N => ?_⟩
  set s := Nat.sqrt (N / 2) with hs
  have hs1 : s * s ≤ N / 2 := Nat.sqrt_le (N / 2)
  have hs2 : N / 2 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (N / 2)
  set A : Finset ℕ := Finset.Icc 1 s ∪ (Finset.Icc (s / 2 + 1) s).image (2 * ·) with hA
  have hmem : ∀ a ∈ A, (1 ≤ a ∧ a ≤ s) ∨ ∃ j, 1 ≤ j ∧ j ≤ s ∧ a = 2 * j := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · left; simpa using h
    · right
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      simp only [Finset.mem_Icc] at hj
      exact ⟨j, by omega, hj.2, rfl⟩
  have hdisj : Disjoint (Finset.Icc 1 s) ((Finset.Icc (s / 2 + 1) s).image (2 * ·)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    simp only [Finset.mem_Icc] at ha hj
    omega
  have hcard : A.card = s + (s - s / 2) := by
    rw [hA, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
    simp
  have hss : 2 * (s * s) ≤ N := by omega
  have hvalid : ∀ a ∈ A, ∀ b ∈ A, Nat.lcm a b ≤ N := by
    intro a ha b hb
    have hle : ∀ x y : ℕ, 0 < x → 0 < y → Nat.lcm x y ≤ x * y := fun x y hx hy =>
      Nat.le_of_dvd (Nat.mul_pos hx hy) (Nat.lcm_dvd_mul x y)
    rcases hmem a ha with ⟨ha1, ha2⟩ | ⟨i, hi1, hi2, rfl⟩ <;>
      rcases hmem b hb with ⟨hb1, hb2⟩ | ⟨j, hj1, hj2, rfl⟩
    · have := hle a b (by omega) (by omega)
      have := Nat.mul_le_mul ha2 hb2
      omega
    · have := hle a (2 * j) (by omega) (by omega)
      have := Nat.mul_le_mul ha2 hj2
      have : a * (2 * j) = 2 * (a * j) := by ring
      omega
    · have := hle (2 * i) b (by omega) (by omega)
      have := Nat.mul_le_mul hi2 hb2
      have : 2 * i * b = 2 * (i * b) := by ring
      omega
    · rw [Nat.lcm_mul_left]
      have := hle i j (by omega) (by omega)
      have := Nat.mul_le_mul hi2 hj2
      omega
  have hsub : A ⊆ Finset.Icc 1 N := by
    intro a ha
    rw [Finset.mem_Icc]
    rcases hmem a ha with ⟨h1, h2⟩ | ⟨j, hj1, hj2, rfl⟩
    · have := Nat.le_mul_self s
      omega
    · have := Nat.le_mul_self s
      omega
  have hbdd : BddAbove {k | ∃ B : Finset ℕ,
      B ⊆ Finset.Icc 1 N ∧ (∀ a ∈ B, ∀ b ∈ B, Nat.lcm a b ≤ N) ∧ B.card = k} := by
    refine ⟨N, ?_⟩
    rintro k ⟨B, hB, -, rfl⟩
    simpa using Finset.card_le_card hB
  have hg : A.card ≤ Erdos441.g N := le_csSup hbdd ⟨A, hsub, hvalid, rfl⟩
  have hN : (N : ℝ) ≤ 2 * ((s : ℝ) + 1) ^ 2 := by
    have h : N ≤ 2 * ((s + 1) * (s + 1)) := by omega
    have h2 : (N : ℝ) ≤ 2 * (((s : ℝ) + 1) * ((s : ℝ) + 1)) := by exact_mod_cast h
    rw [sq]; exact h2
  have hsqrt : √(9 / 8 * (N : ℝ)) ≤ 3 / 2 * ((s : ℝ) + 1) := by
    rw [show 3 / 2 * ((s : ℝ) + 1) = √((3 / 2 * ((s : ℝ) + 1)) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    nlinarith
  have h3 : 3 * s ≤ 2 * A.card := by rw [hcard]; omega
  have h3r : 3 * (s : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast h3
  have hgr : (A.card : ℝ) ≤ (Erdos441.g N : ℝ) := by exact_mod_cast hg
  linarith
end Submission
