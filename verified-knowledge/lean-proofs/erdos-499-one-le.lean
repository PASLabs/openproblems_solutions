import FormalConjectures.ErdosProblems.«499»

namespace Submission

theorem solution : type_of% @Erdos499.erdos_499.variants.one_le := by
  intro n hn M hM
  classical
  obtain ⟨w, hw0, hw1, hw3⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hent : ∀ i j, M i j = ∑ σ : Equiv.Perm (Fin n), if σ i = j then w σ else 0 := by
    intro i j
    rw [← hw3]
    simp [Matrix.sum_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hge : ∀ σ : Equiv.Perm (Fin n), ∀ i, w σ ≤ M i (σ i) := by
    intro σ i
    rw [hent i (σ i)]
    have := Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin n) => if τ i = σ i then w τ else 0)
      (fun τ _ => ite_nonneg (hw0 τ) le_rfl) (Finset.mem_univ σ)
    simpa using this
  have key : ∀ i, ∑ σ : Equiv.Perm (Fin n), w σ * M i (σ i) = ∑ j, M i j * M i j := by
    intro i
    calc ∑ σ : Equiv.Perm (Fin n), w σ * M i (σ i)
        = ∑ σ : Equiv.Perm (Fin n), ∑ j, (if σ i = j then w σ else 0) * M i j := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp [ite_mul]
      _ = ∑ j, ∑ σ : Equiv.Perm (Fin n), (if σ i = j then w σ else 0) * M i j :=
          Finset.sum_comm
      _ = ∑ j, M i j * M i j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, ← hent]
  have hrow : ∀ i, 1 ≤ (n : ℝ) * ∑ j, M i j * M i j := by
    intro i
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => M i j)
    rw [sum_row_of_mem_doublyStochastic hM i] at h
    simpa [sq] using h
  have htot : 1 ≤ ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, M i (σ i) := by
    have e : ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, M i (σ i)
        = ∑ i, ∑ j, M i j * M i j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => key i
    rw [e]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : (n : ℝ) ≤ ∑ i : Fin n, (n : ℝ) * ∑ j, M i j * M i j := by
      calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => hrow i
    rw [← Finset.mul_sum] at hs
    nlinarith
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, M i (σ i) < ∑ σ : Equiv.Perm (Fin n), w σ := by
    obtain ⟨τ, -, hτ⟩ : ∃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), 0 < w τ := by
      by_contra h
      push_neg at h
      have : ∑ σ : Equiv.Perm (Fin n), w σ ≤ 0 := Finset.sum_nonpos h
      linarith
    apply Finset.sum_lt_sum
    · intro σ _
      rcases (hw0 σ).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have hne : ∀ i, M i (σ i) ≠ 0 := fun i => (lt_of_lt_of_le hpos (hge σ i)).ne'
        have := hcon σ hne
        nlinarith
    · refine ⟨τ, Finset.mem_univ _, ?_⟩
      have hne : ∀ i, M i (τ i) ≠ 0 := fun i => (lt_of_lt_of_le hτ (hge τ i)).ne'
      have := hcon τ hne
      nlinarith
  linarith

end Submission
