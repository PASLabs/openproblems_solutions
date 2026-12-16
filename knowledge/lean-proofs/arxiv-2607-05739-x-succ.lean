import FormalConjectures.Arxiv.«2607.05739».TanArctanSum
namespace Submission
open Arxiv.«2607.05739»
theorem recA (n : ℕ) : A (n + 1) = A n - (n + 1) * B n := by
  simp only [A, B, gaussProd]
  rw [Finset.prod_Icc_succ_top (by omega), Zsqrtd.re_mul]
  push_cast; ring
theorem recB (n : ℕ) : B (n + 1) = B n + (n + 1) * A n := by
  simp only [A, B, gaussProd]
  rw [Finset.prod_Icc_succ_top (by omega), Zsqrtd.im_mul]
  push_cast; ring
theorem inv (m : ℕ) : ¬ (3 : ℤ) ∣ A (3 * m) ∧ (3 : ℤ) ∣ B (3 * m) ∧
    ¬ (3 : ℤ) ∣ A (3 * m + 1) ∧ ¬ (3 : ℤ) ∣ A (3 * m + 2) := by
  induction m with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  | succ m ih =>
    obtain ⟨h1, h2, -, -⟩ := ih
    have e : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by ring
    obtain ⟨c, hc⟩ := h2
    have a1 := recA (3 * m)
    have b1 := recB (3 * m)
    have a2 := recA (3 * m + 1)
    have b2 := recB (3 * m + 1)
    have a3 := recA (3 * m + 1 + 1)
    have b3 := recB (3 * m + 1 + 1)
    have a4 := recA (3 * m + 1 + 1 + 1)
    have b4 := recB (3 * m + 1 + 1 + 1)
    have a5 := recA (3 * m + 1 + 1 + 1 + 1)
    rw [e]
    push_cast at *
    generalize A (3 * m) = a at *
    generalize B (3 * m) = b at *
    generalize A (3 * m + 1) = x1 at *
    generalize B (3 * m + 1) = y1 at *
    generalize A (3 * m + 1 + 1) = x2 at *
    generalize B (3 * m + 1 + 1) = y2 at *
    generalize A (3 * m + 1 + 1 + 1) = x3 at *
    generalize B (3 * m + 1 + 1 + 1) = y3 at *
    generalize A (3 * m + 1 + 1 + 1 + 1) = x4 at *
    generalize B (3 * m + 1 + 1 + 1 + 1) = y4 at *
    have t : ((3 : ℤ) : ZMod 3) = 0 := by decide
    have t3 : (3 : ZMod 3) = 0 := by decide
    have k1 : ¬ ((a : ℤ) : ZMod 3) = 0 := fun h => h1 ((ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 h)
    have X3 : ((x3 : ℤ) : ZMod 3) = -a := by
      subst a1 b1 a2 b2 a3 hc; push_cast
      ring_nf; reduce_mod_char
    have Y3 : ((y3 : ℤ) : ZMod 3) = 0 := by
      subst a1 b1 a2 b2 b3 hc; push_cast
      ring_nf; reduce_mod_char
    have X4 : ((x4 : ℤ) : ZMod 3) = -a := by
      rw [a4]; push_cast; rw [X3, Y3]; ring
    have Y4 : ((y4 : ℤ) : ZMod 3) = -a := by
      rw [b4]; push_cast; rw [X3, Y3]; linear_combination (-(m : ZMod 3) * a - a) * t3
    refine ⟨fun h => k1 ?_, ?_, fun h => k1 ?_, fun h => k1 ?_⟩
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd x3 3).2 h
      linear_combination -this + X3
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd y3 3).1 Y3
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd x4 3).2 h
      linear_combination -this + X4
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h
      have e2 : (3 * m + 1 + 1 + 1 + 2) = 3 * m + 1 + 1 + 1 + 1 + 1 := rfl
      rw [e2, a5] at this; push_cast at this; rw [X4, Y4] at this
      linear_combination this - ((m : ZMod 3) + 1) * a * t3
theorem ne0 (n : ℕ) : A n ≠ 0 := by
  intro h
  obtain ⟨h1, -, h2, h3⟩ := inv (n / 3)
  have : n = 3 * (n / 3) ∨ n = 3 * (n / 3) + 1 ∨ n = 3 * (n / 3) + 2 := by omega
  rcases this with e | e | e
  · rw [← e, h] at h1; exact h1 (dvd_zero _)
  · rw [← e, h] at h2; exact h2 (dvd_zero _)
  · rw [← e, h] at h3; exact h3 (dvd_zero _)
theorem solution : type_of% @Arxiv.«2607.05739».x_succ := by
  intro n hn
  have h0 : (A n : ℚ) ≠ 0 := by exact_mod_cast ne0 n
  have h1 : (A n : ℚ) - (n + 1) * B n ≠ 0 := by
    have := ne0 (n + 1)
    rw [recA] at this; exact_mod_cast this
  have h2 : (1 : ℚ) - (n + 1) * (B n / A n) ≠ 0 := by
    intro h; apply h1; field_simp at h; linear_combination h
  simp only [x]
  rw [recA, recB, div_eq_div_iff (by push_cast; exact h1) h2]
  push_cast
  field_simp
end Submission
