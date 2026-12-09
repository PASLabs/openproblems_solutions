import FormalConjectures.Mathoverflow.«75792»

namespace Submission

open Mathoverflow75792

theorem addcase (m n a b : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hA : m ^ 3 ≤ 3 ^ a) (hB : n ^ 3 ≤ 3 ^ b) : (m + n) ^ 3 ≤ 3 ^ (a + b) := by
  rw [pow_add]
  have key : ∀ (m n a b : ℕ), 1 ≤ m → 1 ≤ n → a = 1 → 1 ≤ b → m ^ 3 ≤ 3 ^ a → n ^ 3 ≤ 3 ^ b →
      (m + n) ^ 3 ≤ 3 ^ a * 3 ^ b := by
    intro m n a b hm hn ha hb hA hB
    subst ha
    have hm1 : m = 1 := by
      by_contra h
      have : 2 ≤ m := by omega
      have : 8 ≤ m ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ m ^ 3 := Nat.pow_le_pow_left this 3
      norm_num at hA
      omega
    subst hm1
    have hB3 : 3 ≤ 3 ^ b := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · norm_num; omega
      · have hb2 : 2 ≤ b := by
          by_contra hb2
          have : b = 1 := by omega
          subst this
          norm_num at hB
        have : 9 ≤ 3 ^ b := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb2
        norm_num
        omega
    · have h1 : (1 + n) ^ 3 ≤ 3 * n ^ 3 := by
        have h3 : 3 ≤ n := h
        nlinarith [mul_le_mul h3 h3 (by norm_num) (by omega), Nat.mul_le_mul (mul_le_mul h3 h3 (by norm_num) (by omega)) h3]
      norm_num
      omega
  rcases Nat.eq_or_lt_of_le ha with ha1 | ha2
  · exact key m n a b hm hn ha1.symm hb hA hB
  rcases Nat.eq_or_lt_of_le hb with hb1 | hb2
  · have := key n m b a hn hm hb1.symm ha hB hA
    rw [add_comm, mul_comm]
    exact this
  have hA9 : 9 ≤ 3 ^ a := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha2
  have hB9 : 9 ≤ 3 ^ b := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb2
  have h4 : (m + n) ^ 3 ≤ 4 * (m ^ 3 + n ^ 3) := by
    have : ((m : ℤ) + n) ^ 3 ≤ 4 * ((m : ℤ) ^ 3 + (n : ℤ) ^ 3) := by
      nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ) + n) (sq_nonneg ((m : ℤ) - n))]
    exact_mod_cast this
  have h5 : 4 * (3 ^ a + 3 ^ b) ≤ 3 ^ a * 3 ^ b := by nlinarith
  calc (m + n) ^ 3 ≤ 4 * (m ^ 3 + n ^ 3) := h4
    _ ≤ 4 * (3 ^ a + 3 ^ b) := by omega
    _ ≤ 3 ^ a * 3 ^ b := h5

theorem reach_bound {m k : ℕ} (h : Reachable m k) : 1 ≤ m ∧ 1 ≤ k ∧ m ^ 3 ≤ 3 ^ k := by
  induction h with
  | one => norm_num
  | @add m n a b _ _ ih1 ih2 =>
      exact ⟨by omega, by omega, addcase m n a b ih1.1 ih2.1 ih1.2.1 ih2.2.1 ih1.2.2 ih2.2.2⟩
  | @mul m n a b _ _ ih1 ih2 =>
      refine ⟨Nat.one_le_iff_ne_zero.2 (by have := ih1.1; have := ih2.1; positivity), by omega, ?_⟩
      rw [mul_pow, pow_add]
      exact Nat.mul_le_mul ih1.2.2 ih2.2.2

theorem reach_three_pow (n : ℕ) (hn : 0 < n) : Reachable (3 ^ n) (3 * n) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using Reachable.self 3 (by norm_num)
  | succ n _ ih =>
      have := ih.mul (Reachable.self 3 (by norm_num))
      rw [pow_succ, show 3 * (n + 1) = 3 * n + 3 by ring]
      exact this

theorem solution : type_of% @Mathoverflow75792.complexity_three_pow := by
  intro n hn
  apply le_antisymm (Reachable.complexity_le (reach_three_pow n hn))
  unfold complexity
  rw [dif_neg (by positivity)]
  rw [Nat.le_find_iff]
  intro k hk hR
  have h := (reach_bound hR).2.2
  rw [← pow_mul] at h
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 3)).1 h
  omega

end Submission
