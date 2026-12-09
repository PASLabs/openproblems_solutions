import FormalConjectures.Wikipedia.ThabitNumber
namespace Submission
open ThabitNumber ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma sig_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [sigma_one_apply, hp.sum_divisors]

lemma cop2 {k x : ℕ} (hx : x.Prime) (h2 : x ≠ 2) : Nat.Coprime (2 ^ k) x :=
  Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hx).mpr (Ne.symm h2))

lemma geo2 (i : ℕ) : (∑ k ∈ Finset.range i, 2 ^ k) + 1 = 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem solution : type_of% @ThabitNumber.thabit_amicable_rule := by
  intro n hn hp hq hr
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega] at hp ⊢
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hr ⊢
  have ht2 : 2 ≤ 2 ^ m := by
    have := Nat.le_self_pow (show m ≠ 0 by omega) 2
    exact this
  have e1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have e2 : 2 ^ (2 * m + 1) = 2 * 2 ^ m * 2 ^ m := by ring
  have e3 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by ring
  generalize hT : 2 ^ m = t at ht2 e1 e2 e3
  have hP : thabitNumber m + 1 = 3 * t := by unfold thabitNumber; rw [hT]; omega
  have hQ : thabitNumber (m + 1) + 1 = 6 * t := by unfold thabitNumber; rw [e1]; omega
  have hR : 9 * 2 ^ (2 * m + 1) - 1 + 1 = 18 * t * t := by
    rw [e2]; have : 1 ≤ t * t := Nat.one_le_iff_ne_zero.mpr (by positivity); nlinarith [Nat.sub_add_cancel (show 1 ≤ 9 * (2 * t * t) by nlinarith)]
  have hM : σ 1 (2 ^ (m + 1)) + 1 = 4 * t := by
    rw [sigma_one_apply_prime_pow Nat.prime_two, geo2, e3]
  generalize thabitNumber m = P at hp hP
  generalize thabitNumber (m + 1) = Q at hq hQ
  generalize 9 * 2 ^ (2 * m + 1) - 1 = R at hr hR
  generalize hMd : σ 1 (2 ^ (m + 1)) = M at hM
  rw [e1] at *
  have hP2 : P ≠ 2 := by omega
  have hQ2 : Q ≠ 2 := by omega
  have hR2 : R ≠ 2 := by nlinarith
  have hPQ : P ≠ Q := by omega
  have h2t : 2 * t = 2 ^ (m + 1) := by rw [← hT]; ring
  have c2P : Nat.Coprime (2 * t) P := by rw [h2t]; exact cop2 hp hP2
  have c2Q : Nat.Coprime (2 * t) Q := by rw [h2t]; exact cop2 hq hQ2
  have c2R : Nat.Coprime (2 * t) R := by rw [h2t]; exact cop2 hr hR2
  have cPQ : Nat.Coprime P Q := (Nat.coprime_primes hp hq).mpr hPQ
  have hsa : σ 1 (2 * t * P * Q) = M * (P + 1) * (Q + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.mul c2Q cPQ),
      isMultiplicative_sigma.map_mul_of_coprime c2P, hMd, sig_prime hp, sig_prime hq]
  have hsb : σ 1 (2 * t * R) = M * (R + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime c2R, hMd, sig_prime hr]
  have hPz : (P : ℤ) = 3 * t - 1 := by have := congrArg (Nat.cast : ℕ → ℤ) hP; push_cast at this; linarith
  have hQz : (Q : ℤ) = 6 * t - 1 := by have := congrArg (Nat.cast : ℕ → ℤ) hQ; push_cast at this; linarith
  have hRz : (R : ℤ) = 18 * t * t - 1 := by have := congrArg (Nat.cast : ℕ → ℤ) hR; push_cast at this; linarith
  have hMz : (M : ℤ) = 4 * t - 1 := by have := congrArg (Nat.cast : ℕ → ℤ) hM; push_cast at this; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hsa]; zify; rw [hPz, hQz, hRz, hMz]; ring
  · rw [hsb]; zify; rw [hPz, hQz, hRz, hMz]; ring
  · intro h
    have h2 := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast at h2
    rw [hPz, hQz, hRz] at h2
    have ht0 : (0 : ℤ) < t := by exact_mod_cast (show 0 < t by omega)
    nlinarith
end Submission
