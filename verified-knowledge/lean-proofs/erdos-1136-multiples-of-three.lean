import FormalConjectures.ErdosProblems.«1136»
namespace Submission
lemma per_iff (p : ℕ → Prop) (M : ℕ) (hp : ∀ n, p (n + M) ↔ p n) (q k : ℕ) :
    p (M * q + k) ↔ p k := by
  induction q with
  | zero => simp
  | succ q ih => rw [show M * (q + 1) + k = (M * q + k) + M by ring, hp, ih]

lemma count_mul (p : ℕ → Prop) [DecidablePred p] (M : ℕ) (hp : ∀ n, p (n + M) ↔ p n) (q : ℕ) :
    Nat.count p (M * q) = Nat.count p M * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Nat.count_add, ih, Nat.mul_succ]
    simp only [per_iff p M hp q]

lemma periodic_density (p : ℕ → Prop) [DecidablePred p] (M : ℕ) (hM : 0 < M)
    (hp : ∀ n, p (n + M) ↔ p n) :
    {n | p n}.HasDensity ((Nat.count p M : ℝ) / M) := by
  have key : ∀ b : ℕ, 0 < b → |(Nat.count p b : ℝ) / b - Nat.count p M / M| ≤ M / b := by
    intro b hb
    obtain ⟨t, ht, he⟩ : ∃ t, t ≤ b % M ∧ Nat.count p b = Nat.count p M * (b / M) + t := by
      refine ⟨Nat.count (fun k => p (M * (b / M) + k)) (b % M), Nat.count_le _, ?_⟩
      conv_lhs => rw [← Nat.div_add_mod b M]
      rw [Nat.count_add, count_mul p M hp]
    have hr : b % M < M := Nat.mod_lt _ hM
    have hc : Nat.count p M ≤ M := Nat.count_le _
    have hb2 : (b : ℝ) = M * ((b / M : ℕ) : ℝ) + ((b % M : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod b M).symm
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have htr : (t : ℝ) ≤ ((b % M : ℕ) : ℝ) := by exact_mod_cast ht
    have hrr : ((b % M : ℕ) : ℝ) < M := by exact_mod_cast hr
    have hcr : (Nat.count p M : ℝ) ≤ M := by exact_mod_cast hc
    have hx : (Nat.count p b : ℝ) = Nat.count p M * ((b / M : ℕ) : ℝ) + t := by exact_mod_cast he
    set Q : ℝ := ((b / M : ℕ) : ℝ)
    set R : ℝ := ((b % M : ℕ) : ℝ)
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ Nat.count p M := Nat.cast_nonneg _
    have hnum : (Nat.count p b : ℝ) * M - b * Nat.count p M = t * M - Nat.count p M * R := by
      rw [hx, hb2]; ring
    rw [div_sub_div _ _ hbpos.ne.symm hMpos.ne.symm, hnum, abs_div, abs_of_pos (mul_pos hbpos hMpos),
      div_le_div_iff₀ (mul_pos hbpos hMpos) hbpos]
    have h : |(t : ℝ) * M - Nat.count p M * R| ≤ M * M :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    nlinarith
  have hpd : ∀ b : ℕ, Set.partialDensity {n | p n} Set.univ b = (Nat.count p b : ℝ) / b := by
    intro b
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
    rw [Nat.count_eq_card_filter_range,
      show {n | p n} ∩ Set.Iio b = (((Finset.range b).filter p : Finset ℕ) : Set ℕ) by
        ext; simp [and_comm], Set.ncard_coe_finset, Set.ncard_Iio_nat]
  unfold Set.HasDensity
  simp_rw [hpd]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
  refine ⟨N + 1, fun b hb => ?_⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (key b (by omega)) ?_
  have hbN : (N : ℝ) + 1 ≤ b := by exact_mod_cast hb
  have hMε : (M : ℝ) < N * ε := by rwa [div_lt_iff₀ hε] at hN
  rw [div_lt_iff₀ (by linarith)]
  nlinarith
theorem solution : type_of% @Erdos1136.erdos_1136.variants.multiples_of_three := by
  classical
  refine ⟨?_, ?_⟩
  · rintro a ⟨x, rfl⟩ b ⟨y, rfl⟩ k h
    have h3 : 3 ∣ 2 ^ k := ⟨x + y, by rw [← h]; ring⟩
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
    omega
  · have h := periodic_density (fun n => 3 ∣ n) 3 (by norm_num) (fun n => Nat.dvd_add_self_right)
    rw [show Nat.count (fun n => 3 ∣ n) 3 = 1 by decide] at h
    simpa using h
end Submission
