import FormalConjectures.Wikipedia.ProthPrime
namespace Submission

theorem proth_fwd (N : ℕ) (hp : N.Prime) (h3 : 3 ≤ N) :
    ∃ a : ZMod N, a ^ ((N - 1) / 2) = -1 := by
  haveI := Fact.mk hp
  have hodd : N ≠ 2 := by omega
  have hchar : ringChar (ZMod N) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hodd
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  have ha0 : a ≠ 0 := by
    rintro rfl; exact ha ⟨0, by simp⟩
  have hdiv : (N - 1) / 2 = N / 2 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hodd
    omega
  refine ⟨a, ?_⟩
  rw [hdiv]
  rcases ZMod.pow_div_two_eq_neg_one_or_one N ha0 with h | h
  · exact absurd ((ZMod.euler_criterion N ha0).mpr h) ha
  · exact h

theorem proth_bwd (N k n : ℕ) (hk : Odd k) (hn : 1 ≤ n) (hkn : k < 2 ^ n)
    (hN : N = k * 2 ^ n + 1) (a : ZMod N) (ha : a ^ ((N - 1) / 2) = -1) : N.Prime := by
  have hk1 : 1 ≤ k := hk.pos
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hN3 : 3 ≤ N := by
    have := Nat.mul_le_mul hk1 h2n; rw [hN]; omega
  by_contra hnp
  set p := N.minFac with hpdef
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have := Fact.mk hpp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hN' : N = (k * 2 ^ m) * 2 + 1 := by rw [hN, pow_succ, mul_assoc]
  have hNodd : ¬ 2 ∣ N := by omega
  have hp2 : p ≠ 2 := by
    intro h; rw [h] at hpN; exact hNodd hpN
  let f := ZMod.castHom hpN (ZMod p)
  set b : ZMod p := f a with hb
  have hexp : (N - 1) / 2 = k * 2 ^ m := by
    omega
  have hb1 : b ^ (k * 2 ^ m) = -1 := by
    rw [hb, ← map_pow, ← hexp, ha, map_neg, map_one]
  set c := b ^ k with hc
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    have : Fact (2 < p) := ⟨by have := hpp.two_le; omega⟩
    have := ZMod.neg_one_ne_one (n := p)
    exact this h
  have hc1 : ¬ c ^ (2 ^ m) = 1 := by
    rw [hc, ← pow_mul, hb1]; exact hneg
  have hc2 : c ^ (2 ^ (m + 1)) = 1 := by
    rw [hc, ← pow_mul, pow_succ, ← mul_assoc, pow_mul, hb1]; norm_num
  have hord : orderOf c = 2 ^ (m + 1) := orderOf_eq_prime_pow hc1 hc2
  have hc0 : c ≠ 0 := by
    intro h; rw [h, zero_pow (by positivity)] at hc2; exact zero_ne_one hc2
  have hdvd := ZMod.orderOf_dvd_card_sub_one hc0
  rw [hord] at hdvd
  have hle : 2 ^ (m + 1) ≤ p - 1 := Nat.le_of_dvd (by have := hpp.two_le; omega) hdvd
  have : (2 ^ (m + 1) + 1) ^ 2 ≤ N := by
    calc (2 ^ (m + 1) + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ N := hsq
  rw [hN] at this
  have hkt : k * 2 ^ (m + 1) < 2 ^ (m + 1) * 2 ^ (m + 1) :=
    Nat.mul_lt_mul_of_pos_right hkn (by positivity)
  have hexp2 : (2 ^ (m + 1) + 1) ^ 2 = 2 ^ (m + 1) * 2 ^ (m + 1) + 2 * 2 ^ (m + 1) + 1 := by ring
  omega

theorem solution : type_of% @ProthPrime.proth_primality_criterion := by
  intro N hN
  obtain ⟨k, n, hk, hn, hkn, hNe⟩ := hN
  constructor
  · intro hp
    have hk1 : 1 ≤ k := hk.pos
    have h2n : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact proth_fwd N hp (by have := Nat.mul_le_mul hk1 h2n; rw [hNe]; omega)
  · rintro ⟨a, ha⟩
    exact proth_bwd N k n hk hn hkn hNe a ha

end Submission
