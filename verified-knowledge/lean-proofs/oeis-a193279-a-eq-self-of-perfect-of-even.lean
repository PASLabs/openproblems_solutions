/-
Adapted from Mathlib Archive, PerfectNumbers.lean
https://github.com/leanprover-community/mathlib4/blob/master/Archive/Wiedijk100Theorems/PerfectNumbers.lean
Original work: Aaron Anderson.
Licensed under the Apache License, Version 2.0; see the LICENSE file in this repository.
Modified by PASLabs (2026): adapted to the Solve Open Problems statement and namespace.
-/
import FormalConjectures.OEIS.«193279»
namespace Submission
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

-- Euclid-Euler (Euler direction) adapted from Mathlib Archive, Wiedijk100Theorems/PerfectNumbers
-- by Aaron Anderson, Apache 2.0.
lemma ps (k : ℕ) : 2 * 2 ^ k = 2 ^ (k + 1) := by ring

lemma sig2 (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

lemma two_pow_mul_odd {n : ℕ} (hpos : 0 < n) : ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

lemma euler {n : ℕ} (ev : Even n) (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sig2, ← mul_assoc, ps] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h1 =>
    have j1 : j = 1 := Eq.trans hj.symm h1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h1
    simp [h1, j1]
  | inr h1 =>
    have jcon := Eq.trans hj.symm h1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
        unfold mersenne
        omega
    contrapose hm
    simp [hm]

lemma bits (K : ℕ) : ∀ a < 2 ^ K, ∃ S ⊆ Finset.range K, ∑ i ∈ S, 2 ^ i = a := by
  induction K with
  | zero => intro a ha; exact ⟨∅, by simp, by simp at ha ⊢; omega⟩
  | succ K ih =>
    intro a ha
    rw [pow_succ] at ha
    by_cases h : a < 2 ^ K
    · obtain ⟨S, hS, hs⟩ := ih a h
      exact ⟨S, hS.trans (Finset.range_subset_range.mpr (by omega)), hs⟩
    · obtain ⟨S, hS, hs⟩ := ih (a - 2 ^ K) (by omega)
      have hK : K ∉ S := fun h => by have := hS h; simp at this
      refine ⟨insert K S, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · simp
        · have := hS hx; simp at this ⊢; omega
      · rw [Finset.sum_insert hK, hs]; omega

theorem solution : type_of% @OeisA193279.a_eq_self_of_perfect_of_even := by
  intro n hperf heven
  have hsum := hperf.1
  obtain ⟨k, hq, rfl⟩ := euler heven hperf
  generalize hQ : mersenne (k + 1) = q at hq hsum
  have hq1 : q + 1 = 2 ^ (k + 1) := by
    rw [← hQ, mersenne]; have := Nat.one_le_two_pow (n := k + 1); omega
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hq1; subst hq1; exact absurd hq Nat.not_prime_one
    · exact h
  have hev : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hpk : 2 * 2 ^ k = 2 ^ (k + 1) := ps k
  have hk1 : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
  have hn : 2 ^ k < 2 ^ k * q := by nlinarith
  unfold OeisA193279.a
  have himg : (Nat.properDivisors (2 ^ k * q)).powerset.image (fun s : Finset ℕ => ∑ x ∈ s, x)
      = Finset.range (2 ^ k * q + 1) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_range]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hs
      omega
    · intro hm
      obtain ⟨b, a, hb, ha, hab⟩ : ∃ b a, b < 2 ^ k ∧ a < 2 ^ (k + 1) ∧ m = a + q * b := by
        have hd : q * (m / q) ≤ m := Nat.mul_div_le m q
        have hl : m < q * (m / q + 1) := Nat.lt_mul_div_succ m (by omega)
        rw [Nat.mul_succ] at hl
        by_cases hB : m / q < 2 ^ k
        · exact ⟨m / q, m - q * (m / q), hB, by omega, by omega⟩
        · have h1 : q * 2 ^ k ≤ q * (m / q) := Nat.mul_le_mul_left _ (by omega)
          have h2 : q * (2 ^ k - 1) + q = q * 2 ^ k := by
            rw [Nat.mul_sub_one]; have : q ≤ q * 2 ^ k := Nat.le_mul_of_pos_right _ (by omega)
            omega
          have h3 : q * 2 ^ k = 2 ^ k * q := Nat.mul_comm _ _
          exact ⟨2 ^ k - 1, q, by omega, by omega, by omega⟩
      obtain ⟨Sa, hSa, hsa⟩ := bits (k + 1) a ha
      obtain ⟨Sb, hSb, hsb⟩ := bits k b hb
      have hdis : Disjoint (Sa.image (fun i => 2 ^ i)) (Sb.image (fun i => 2 ^ i * q)) := by
        rw [Finset.disjoint_left]
        intro x hx hx2
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx2
        have hqd : q ∣ 2 ^ i := ⟨2 ^ j, by rw [← hj]; ring⟩
        have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqd)
        omega
      refine ⟨Sa.image (fun i => 2 ^ i) ∪ Sb.image (fun i => 2 ^ i * q), ?_, ?_⟩
      · intro x hx
        rw [Nat.mem_properDivisors]
        rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have hi2 : i ≤ k := by have := hSa hi; simp at this; omega
          have hle : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hi2
          exact ⟨Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 hi2) _, by omega⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have hi2 : i < k := by have := hSb hi; simpa using this
          have hlt : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by omega) hi2
          exact ⟨Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hi2.le) _,
            Nat.mul_lt_mul_of_pos_right hlt (by omega)⟩
      · rw [Finset.sum_union hdis, Finset.sum_image (fun x _ y _ h => Nat.pow_right_injective le_rfl h),
          Finset.sum_image (fun x _ y _ h => Nat.pow_right_injective le_rfl
            (Nat.eq_of_mul_eq_mul_right (by omega) h)),
          ← Finset.sum_mul, hsa, hsb, hab]
        ring
  rw [himg, Finset.card_range]
  simp
end Submission
