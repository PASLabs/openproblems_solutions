import FormalConjectures.Wikipedia.Mersenne
namespace Submission
theorem solution : type_of% @Mersenne.sq_dvd_mersenne_iff_isWieferichPrime := by
  intro q p hq hp hdvd
  have key : p ^ 2 ∣ 2 ^ q - 1 ↔ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
    haveI := Fact.mk hp
    have hd : p ∣ 2 ^ q - 1 := hdvd
    have h1 : (2 : ZMod p) ^ q = 1 := by
      have := (ZMod.natCast_eq_zero_iff (2 ^ q - 1) p).2 hd
      rw [Nat.cast_sub Nat.one_le_two_pow] at this
      push_cast at this
      exact sub_eq_zero.1 this
    have h20 : (2 : ZMod p) ≠ 0 := by
      intro h
      rw [h, zero_pow hq.ne_zero] at h1
      exact zero_ne_one h1
    have h21 : (2 : ZMod p) ≠ 1 := by
      intro h
      have : (1 : ZMod p) = 0 := by linear_combination h
      exact one_ne_zero this
    haveI := Fact.mk hq
    have ho : orderOf (2 : ZMod p) = q := orderOf_eq_prime h1 h21
    obtain ⟨k, hk⟩ : q ∣ p - 1 := by
      rw [← ho]; exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h20)
    have hp1 := hp.two_le
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; omega
      · exact h
    have hkp : ¬ p ∣ k := by
      intro h
      have := Nat.le_of_dvd hk0 h
      have := Nat.le_mul_of_pos_left k hq.pos
      omega
    have cst : ∀ m : ℕ, (p ^ 2 ∣ 2 ^ m - 1) ↔ ((p : ℤ) ^ 2 ∣ (2 : ℤ) ^ m - 1) := by
      intro m
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub Nat.one_le_two_pow]
      push_cast; rfl
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have hdi : (p : ℤ) ∣ (2 : ℤ) ^ q - 1 := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub Nat.one_le_two_pow] at hd
      push_cast at hd; exact hd
    have hx : ¬ (p : ℤ) ∣ (2 : ℤ) ^ q := by
      intro h
      have := dvd_sub h hdi
      rw [sub_sub_cancel] at this
      exact hpi.not_dvd_one this
    have he := emultiplicity_pow_sub_pow_of_prime hpi (x := (2 : ℤ) ^ q) (y := 1) hdi hx
      (n := k) (by exact_mod_cast hkp)
    rw [one_pow, ← pow_mul, ← hk] at he
    rw [cst, cst, pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, he]
  exact key.trans ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩
end Submission
