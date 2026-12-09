import FormalConjectures.ErdosProblems.«1148»
namespace Submission

theorem solution : type_of% @Erdos1148.erdos_1148.variants.weaker := by
  intro n
  show ∃ x y z : ℕ, _
  have h1 := Nat.sqrt_le' n
  have h2 := Nat.lt_succ_sqrt' n
  have hs : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
  have hs0 := Real.sqrt_nonneg (n : ℝ)
  generalize Real.sqrt (n : ℝ) = S at hs hs0 ⊢
  generalize Nat.sqrt n = a at h1 h2 hs
  obtain ⟨r, rfl⟩ : ∃ r, n = a ^ 2 + r := ⟨n - a ^ 2, (Nat.add_sub_of_le h1).symm⟩
  have h2' : a ^ 2 + r < (a + 1) ^ 2 := h2
  have hr : r ≤ 2 * a := by nlinarith
  obtain ⟨k, hk | hk | hk | hk⟩ : ∃ k, r = 4 * k ∨ r = 4 * k + 1 ∨ r = 4 * k + 2 ∨ r = 4 * k + 3 :=
    ⟨r / 4, by omega⟩
  · subst hk
    rcases k with _ | j
    · refine ⟨a, 0, 0, by simp, ?_, ?_, ?_⟩ <;> push_cast <;> nlinarith
    · obtain ⟨t, rfl⟩ : ∃ t, a = 2 * j + 2 + t := ⟨a - (2 * j + 2), by omega⟩
      refine ⟨2 * j + 2 + t, j + 2, j, (Nat.sub_eq_of_eq_add (by ring)).symm, ?_, ?_, ?_⟩ <;>
        push_cast at hs ⊢ <;> nlinarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) j]
  · subst hk
    obtain ⟨t, rfl⟩ : ∃ t, a = 2 * k + 1 + t := ⟨a - (2 * k + 1), by omega⟩
    refine ⟨2 * k + 1 + t, 2 * k + 1, 2 * k, (Nat.sub_eq_of_eq_add (by ring)).symm, ?_, ?_, ?_⟩ <;>
      push_cast at hs ⊢ <;> nlinarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) k]
  · subst hk
    obtain ⟨t, rfl⟩ : ∃ t, a = 2 * k + 1 + t := ⟨a - (2 * k + 1), by omega⟩
    refine ⟨2 * k + 2 + t, t, t + 1, (Nat.sub_eq_of_eq_add (by ring)).symm, ?_, ?_, ?_⟩ <;>
      push_cast at hs ⊢ <;> nlinarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) k]
  · subst hk
    obtain ⟨t, rfl⟩ : ∃ t, a = 2 * k + 2 + t := ⟨a - (2 * k + 2), by omega⟩
    refine ⟨2 * k + 2 + t, 2 * k + 2, 2 * k + 1, (Nat.sub_eq_of_eq_add (by ring)).symm, ?_, ?_, ?_⟩ <;>
      push_cast at hs ⊢ <;> nlinarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) k]

end Submission
