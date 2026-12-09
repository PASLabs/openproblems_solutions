import FormalConjectures.ErdosProblems.«652»
namespace Submission
open scoped EuclideanGeometry
noncomputable def w (t : ℕ) : ℝ² := !₂[1, (t : ℝ)]
noncomputable def v (t : ℕ) : ℝ² := (‖w t‖)⁻¹ • w t
lemma w0 (t : ℕ) : w t 0 = 1 := by simp [w]
lemma w1 (t : ℕ) : w t 1 = t := by simp [w]
lemma wne (t : ℕ) : w t ≠ 0 := fun h => by have := w0 t; rw [h] at this; simp at this
lemma vnorm (t : ℕ) : ‖v t‖ = 1 := norm_smul_inv_norm (wne t)
lemma vinj : Function.Injective v := by
  intro s t h
  have h0 := congrArg (fun z : ℝ² => z 0) h
  have h1 := congrArg (fun z : ℝ² => z 1) h
  simp only [v, PiLp.smul_apply, smul_eq_mul, w0, w1, mul_one] at h0 h1
  rw [h0] at h1
  have : (‖w t‖)⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (wne t))
  exact_mod_cast mul_left_cancel₀ this h1
theorem solution : type_of% @Erdos652.erdos_652.variants.first := by
  intro n hn
  classical
  set S := (Finset.range (n - 1)).image v with hS
  have h0S : (0 : ℝ²) ∉ S := by
    intro h
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp h
    have := vnorm t
    rw [ht] at this
    simp at this
  refine ⟨insert 0 S, ?_, 0, Finset.mem_insert_self _ _, ?_⟩
  · rw [Finset.card_insert_of_notMem h0S, hS, Finset.card_image_of_injective _ vinj,
      Finset.card_range]
    omega
  · unfold distinctDistancesFrom
    convert (show ((S.image fun x => dist x (0 : ℝ²)) : Finset ℝ).card = 1 from ?_)
    · ext y
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact absurd h2 h1
        · exact h2
      · intro h
        exact ⟨fun e => h0S (e ▸ h), Or.inr h⟩
    · rw [Finset.card_eq_one]
      refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_image.mpr ⟨v 0, Finset.mem_image.mpr ⟨0, by simp; omega, rfl⟩,
          by rw [dist_zero_right, vnorm]⟩
      · intro d hd
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
        rw [dist_zero_right, vnorm]
end Submission
