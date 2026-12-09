import FormalConjectures.ErdosProblems.«929»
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
theorem solution : type_of% @Erdos929.erdos_929.variants.trivial_upper := by
  intro k
  classical
  apply Erdos929.S_le
  have hdvd : ∀ q, 0 < q → q ≤ k + 1 → q ∣ (k + 1).factorial := fun q h1 h2 => Nat.dvd_factorial h1 h2
  have hM0 : 0 < (k + 1).factorial := Nat.factorial_pos _
  have hM1 : k + 1 ≤ (k + 1).factorial := Nat.self_le_factorial _
  generalize (k + 1).factorial = M at hdvd hM0 hM1
  have hM := hM0
  have hp : ∀ n, Erdos929.AllHaveSmallPrimeFactor (k + 1) k (n + M) ↔
      Erdos929.AllHaveSmallPrimeFactor (k + 1) k n := by
    intro n
    unfold Erdos929.AllHaveSmallPrimeFactor
    apply forall₂_congr
    intro i hi
    apply exists_congr
    intro q
    constructor
    · rintro ⟨hq, hqk, hd⟩
      refine ⟨hq, hqk, ?_⟩
      rw [show n + M + i = M + (n + i) by ring] at hd
      exact (Nat.dvd_add_right (hdvd q hq.pos hqk)).mp hd
    · rintro ⟨hq, hqk, hd⟩
      refine ⟨hq, hqk, ?_⟩
      rw [show n + M + i = M + (n + i) by ring]
      exact dvd_add (hdvd q hq.pos hqk) hd
  refine ⟨_, ?_, periodic_density _ M hM hp⟩
  obtain ⟨w, hwM, hw⟩ : ∃ w < M, Erdos929.AllHaveSmallPrimeFactor (k + 1) k w := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, hM, by simp [Erdos929.AllHaveSmallPrimeFactor]⟩
    · refine ⟨1, ?_, ?_⟩
      · omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        refine ⟨(1 + i).minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd _⟩
        have := Nat.minFac_le (show 0 < 1 + i by omega)
        omega
  have h1 : 1 ≤ Nat.count (Erdos929.AllHaveSmallPrimeFactor (k + 1) k) (w + 1) := by
    rw [Nat.count_succ, if_pos hw]; omega
  have h2 := Nat.count_monotone (Erdos929.AllHaveSmallPrimeFactor (k + 1) k) hwM
  have h3 : (1 : ℝ) ≤ Nat.count (Erdos929.AllHaveSmallPrimeFactor (k + 1) k) M := by
    exact_mod_cast h1.trans h2
  have h4 : (0 : ℝ) < M := by exact_mod_cast hM
  positivity
end Submission
