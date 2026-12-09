import FormalConjectures.ErdosProblems.«673»
namespace Submission

noncomputable def F (n i : ℕ) : ℝ := (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1)

theorem solution : type_of% @Erdos673.erdos_673.variants.tao := by
  intro n m hn hm hmn
  have hf : (Set.ofPred (· ∣ n)).Finite :=
    (Set.finite_le_nat n).subset (fun d (hd : d ∣ n) => Nat.le_of_dvd hn hd)
  have hcard : hf.toFinset.card = n.divisors.card := by
    congr 1; ext d; simp [Nat.mem_divisors, hn.ne']
  have hG : Erdos673.G n = ∑ i ∈ Finset.range (n.divisors.card - 1), F n i :=
    Fin.sum_univ_eq_sum_range (F n) _
  rw [hG]
  have hpos : ∀ i, i < n.divisors.card → 0 < Nat.nth (· ∣ n) i := fun i hi =>
    Nat.pos_of_dvd_of_pos (Nat.nth_mem_of_lt_card (p := (· ∣ n)) hf (hcard ▸ hi)) hn
  have hterm : ∀ i, 0 ≤ F n i := fun _ => by unfold F; positivity
  constructor
  · have hcnt : ∀ d ∈ (n / m).divisors, d ∣ n ∧ Nat.count (· ∣ n) d + 1 < n.divisors.card ∧
        (1 / m : ℝ) ≤ F n (Nat.count (· ∣ n) d) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      have hk : m * (n / m) = n := Nat.mul_div_cancel' hmn
      have hdn : d ∣ n := hd.1.trans (Nat.div_dvd_of_dvd hmn)
      have hmdn : m * d ∣ n := by
        rw [← hk]; exact Nat.mul_dvd_mul_left m hd.1
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hd.2)
      have hdlt : d < m * d := by nlinarith
      obtain ⟨j, hj, hjd⟩ := Nat.exists_lt_card_finite_nth_eq hf hdn
      obtain ⟨k, hk', hkd⟩ := Nat.exists_lt_card_finite_nth_eq hf hmdn
      have hc : Nat.count (· ∣ n) d = j := by
        rw [← hjd]; exact Nat.count_nth_of_lt_card_finite hf hj
      have hjk : j < k := Nat.lt_of_nth_lt_nth_of_lt_card hf (by rw [hjd, hkd]; exact hdlt) hj
      have hle : Nat.nth (· ∣ n) (j + 1) ≤ m * d := by
        rw [← hkd]; exact Nat.nth_le_nth_of_lt_card hf (by omega) hk'
      rw [hcard] at hj hk'
      refine ⟨hdn, by omega, ?_⟩
      rw [hc]
      unfold F
      rw [hjd]
      have hp : 0 < Nat.nth (· ∣ n) (j + 1) := hpos _ (by omega)
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hp)]
      have : (Nat.nth (· ∣ n) (j + 1) : ℝ) ≤ m * d := by exact_mod_cast hle
      linarith
    calc ((n / m).divisors.card : ℝ) / m = ∑ d ∈ (n / m).divisors, (1 / m : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ d ∈ (n / m).divisors, F n (Nat.count (· ∣ n) d) :=
          Finset.sum_le_sum fun d hd => (hcnt d hd).2.2
      _ = ∑ i ∈ (n / m).divisors.image (Nat.count (· ∣ n)), F n i := by
          rw [Finset.sum_image]
          intro a ha b hb h
          have := congrArg (Nat.nth (· ∣ n)) h
          rwa [Nat.nth_count (p := (· ∣ n)) (hcnt a ha).1, Nat.nth_count (p := (· ∣ n)) (hcnt b hb).1] at this
      _ ≤ ∑ i ∈ Finset.range (n.divisors.card - 1), F n i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hi
            have := (hcnt d hd).2.1
            rw [Finset.mem_range]; omega
          · intro i _ _; exact hterm i
  · calc ∑ i ∈ Finset.range (n.divisors.card - 1), F n i
          ≤ ∑ i ∈ Finset.range (n.divisors.card - 1), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_range] at hi
          have h1 : Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) (i + 1) :=
            Nat.nth_lt_nth_of_lt_card hf (Nat.lt_succ_self i) (by rw [hcard]; omega)
          have h2 := hpos (i + 1) (by omega)
          unfold F
          exact div_le_one_of_le₀ (by exact_mod_cast h1.le) (by positivity)
      _ = ((n.divisors.card - 1 : ℕ) : ℝ) := by simp
      _ ≤ n.divisors.card := by exact_mod_cast Nat.sub_le _ _
end Submission
