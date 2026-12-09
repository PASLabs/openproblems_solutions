import FormalConjectures.Arxiv.«2607.05739».TanArctanSum
namespace Submission
open Arxiv.«2607.05739»

lemma polar (n : ℕ) : ∃ r : ℝ, 0 < r ∧
    ((A n : ℤ) : ℝ) = r * Real.cos (∑ k ∈ Finset.Icc 1 n, Real.arctan k) ∧
    ((B n : ℤ) : ℝ) = r * Real.sin (∑ k ∈ Finset.Icc 1 n, Real.arctan k) := by
  induction n with
  | zero => exact ⟨1, one_pos, by simp [A, gaussProd], by simp [B, gaussProd]⟩
  | succ n ih =>
    obtain ⟨r, hr, hA, hB⟩ := ih
    have hZ : gaussProd (n + 1) = gaussProd n * ⟨1, ((n + 1 : ℕ) : ℤ)⟩ := by
      unfold gaussProd; rw [Finset.prod_Icc_succ_top (by omega)]
    have hAs : ((A (n + 1) : ℤ) : ℝ) = (A n : ℝ) - ((n : ℝ) + 1) * (B n : ℝ) := by
      simp only [A, B, hZ, Zsqrtd.re_mul]; push_cast; ring
    have hBs : ((B (n + 1) : ℤ) : ℝ) = (B n : ℝ) + ((n : ℝ) + 1) * (A n : ℝ) := by
      simp only [A, B, hZ, Zsqrtd.im_mul]; push_cast; ring
    have hpos : (0 : ℝ) < 1 + ((n : ℝ) + 1) ^ 2 := by positivity
    have hs : 0 < Real.sqrt (1 + ((n : ℝ) + 1) ^ 2) := Real.sqrt_pos.mpr hpos
    refine ⟨r * Real.sqrt (1 + ((n : ℝ) + 1) ^ 2), mul_pos hr hs, ?_, ?_⟩
    · rw [hAs, Finset.sum_Icc_succ_top (by omega), Real.cos_add, Real.cos_arctan,
        Real.sin_arctan, hA, hB]
      push_cast
      field_simp
    · rw [hBs, Finset.sum_Icc_succ_top (by omega), Real.sin_add, Real.cos_arctan,
        Real.sin_arctan, hA, hB]
      push_cast
      field_simp

theorem solution : type_of% @Arxiv.«2607.05739».x_eq_tan_sum_arctan := by
  intro n hn
  obtain ⟨r, hr, hA, hB⟩ := polar n
  rw [Real.tan_eq_sin_div_cos]
  unfold x
  push_cast
  rw [hA, hB, mul_div_mul_left _ _ hr.ne.symm]
end Submission
