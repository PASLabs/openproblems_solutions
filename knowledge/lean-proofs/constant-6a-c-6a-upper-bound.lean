import FormalConjectures.OptimizationConstants.«6a»
namespace Submission
theorem solution : type_of% @Constant6a.c6a_upper_bound := by
  unfold Constant6a.C6a
  apply Real.sSup_le _ (by norm_num)
  intro c hc
  obtain ⟨i, hi⟩ := hc {∅, {0}} (by decide) (by decide)
  have h2 : ({∅, {0}} : Finset (Finset ℕ)).card = 2 := by decide
  rw [h2] at hi
  by_cases h0 : i = 0
  · subst h0
    have h1 : (({∅, {0}} : Finset (Finset ℕ)).filter (fun x => 0 ∈ x)).card = 1 := by decide
    rw [h1] at hi
    push_cast at hi
    linarith
  · have h1 : (({∅, {0}} : Finset (Finset ℕ)).filter (fun x => i ∈ x)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [h0]
    rw [h1] at hi
    push_cast at hi
    linarith
end Submission
