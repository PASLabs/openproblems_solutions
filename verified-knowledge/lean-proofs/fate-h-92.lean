import FATEH.«92»
namespace Submission
theorem solution : type_of% @exists_factor_principal_ideal := by
  intro R _ _ n p h0 hinj e
  classical
  have hne : ∀ i, (p i).asIdeal ≠ ⊤ := fun i => (p i).isPrime.ne_top
  have hpr : ∀ i, Prime (p i).asIdeal := fun i => Ideal.prime_of_isPrime (h0 i) (p i).isPrime
  have hd : ∀ i j, i ≠ j → (p i).asIdeal ≠ (p j).asIdeal := fun i j hij h =>
    hij (hinj (PrimeSpectrum.ext h))
  choose x hx1 hx2 using fun i => Ideal.exists_mem_pow_notMem_pow_succ (p i).asIdeal (h0 i) (hne i) (e i)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := Finset.univ)
    (fun i => (p i).asIdeal) (fun i => e i + 1) (fun i _ => hpr i)
    (fun i _ j _ hij => hd i j hij) (fun i => x i)
  have hy1 : ∀ i, y ∈ (p i).asIdeal ^ e i := by
    intro i
    have := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) (hy i (Finset.mem_univ i))) (hx1 i)
    simpa using this
  have hy2 : ∀ i, y ∉ (p i).asIdeal ^ (e i + 1) := by
    intro i h
    apply hx2 i
    have := Ideal.sub_mem _ h (hy i (Finset.mem_univ i))
    simpa using this
  obtain ⟨a, ha0, ha1, ha2⟩ : ∃ a : R, a ≠ 0 ∧ (∀ i, a ∈ (p i).asIdeal ^ e i) ∧
      ∀ i, a ∉ (p i).asIdeal ^ (e i + 1) := by
    rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i⟩⟩
    · exact ⟨1, one_ne_zero, fun i => hn.elim i, fun i => hn.elim i⟩
    · refine ⟨y, ?_, hy1, hy2⟩
      rintro rfl
      exact hy2 i (Ideal.zero_mem _)
  have hdvd : (∏ i : Fin n, (p i).asIdeal ^ e i) ∣ Ideal.span {a} := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      have hc : IsCoprime (p i).asIdeal (p j).asIdeal := by
        have := (p i).isPrime.isMaximal (h0 i)
        have := (p j).isPrime.isMaximal (h0 j)
        exact Ideal.isCoprime_iff_sup_eq.2 (Ideal.IsMaximal.coprime_of_ne ‹_› ‹_› (hd i j hij))
      exact hc.pow
    · intro i _
      rw [Ideal.dvd_span_singleton]
      exact ha1 i
  obtain ⟨J, hJ⟩ := hdvd
  refine ⟨a, J, ha0, by rw [hJ, mul_comm], ?_⟩
  rintro i ⟨K, hK⟩
  apply ha2 i
  rw [← Ideal.dvd_span_singleton, hJ, hK, pow_succ]
  exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun i => (p i).asIdeal ^ e i) (Finset.mem_univ i))
    (Dvd.intro_left K rfl)
end Submission
