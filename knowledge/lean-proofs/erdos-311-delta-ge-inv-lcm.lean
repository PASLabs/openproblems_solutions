import FormalConjectures.ErdosProblems.«311»
namespace Submission
open Finset
theorem solution : type_of% @Erdos311.delta_ge_inv_lcm := by
  intro N
  set L : ℕ := (Icc 1 N).lcm id with hL
  have hL0 : L ≠ 0 := by
    rw [hL, Ne, Finset.lcm_eq_zero_iff]
    simp
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL0
  unfold Erdos311.delta
  refine le_csInf ?_ ?_
  · exact ⟨1, one_ne_zero, ∅, Finset.empty_subset _, by simp⟩
  rintro x ⟨hx, A, hA, rfl⟩
  have hdvd : ∀ n ∈ A, n ∣ L := fun n hn => Finset.dvd_lcm (hA hn)
  have hpos : ∀ n ∈ A, n ≠ 0 := fun n hn => by have := hA hn; simp at this; omega
  set k : ℕ := ∑ n ∈ A, L / n
  have key : (L : ℝ) * (1 - ∑ n ∈ A, (1 : ℝ) / n) = (((L : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, mul_sub, mul_one, Finset.mul_sum]
    congr 1
    simp only [k, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hpos n hn
    rw [Nat.cast_div (hdvd n hn) hn0]
    field_simp
  set m : ℤ := (L : ℤ) - (k : ℤ)
  have hm : m ≠ 0 := by
    intro h0
    apply hx
    have : (L : ℝ) * (1 - ∑ n ∈ A, (1 : ℝ) / n) = 0 := by rw [key, h0]; simp
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hLpos.ne.symm
    · rw [h, abs_zero]
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have heq : |1 - ∑ n ∈ A, (1 : ℝ) / n| = |(m : ℝ)| / L := by
    rw [← key, abs_mul, abs_of_pos hLpos]; field_simp
  rw [heq]
  exact div_le_div_of_nonneg_right h1 hLpos.le
end Submission
