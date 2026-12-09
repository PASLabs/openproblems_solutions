import FormalConjectures.ErdosProblems.«770»
namespace Submission

def G (n M : ℕ) : ℕ := ((Finset.Icc 2 M).image fun i => i ^ n - 1).gcd id

lemma roots_le {q : ℕ} [Fact q.Prime] {n : ℕ} (hn : 0 < n) (S : Finset (ZMod q))
    (hS : ∀ x ∈ S, x ^ n = 1) : S.card ≤ n := by
  have hsub : S ⊆ Polynomial.nthRootsFinset n (1 : ZMod q) := fun x hx =>
    (Polynomial.mem_nthRootsFinset hn 1).2 (hS x hx)
  refine (Finset.card_le_card hsub).trans ?_
  rw [Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n 1)

lemma dvd_iff {q i n : ℕ} (hi : 1 ≤ i) : q ∣ i ^ n - 1 ↔ ((i : ZMod q)) ^ n = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hi), Nat.cast_pow,
    Nat.cast_one, sub_eq_zero]

lemma gcd_dvd_iff {d n M : ℕ} : d ∣ G n M ↔ ∀ i, 2 ≤ i → i ≤ M → d ∣ i ^ n - 1 := by
  unfold G
  rw [Finset.dvd_gcd_iff]
  constructor
  · intro h i h1 h2
    exact h _ (Finset.mem_image.2 ⟨i, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩)
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    rw [Finset.mem_Icc] at hi
    exact h i hi.1 hi.2

lemma not_small {q n M : ℕ} (hq : q.Prime) (hn : 1 ≤ n)
    (h : ∀ i, 2 ≤ i → i ≤ M → q ∣ i ^ n - 1) (hM : q ≤ M) : False := by
  have h1 := h q hq.two_le hM
  have h2 : q ∣ q ^ n := dvd_pow_self q (by omega)
  have h3 : q ∣ q ^ n - (q ^ n - 1) := Nat.dvd_sub h2 h1
  have h4 : q ^ n - (q ^ n - 1) = 1 := by
    have := Nat.one_le_pow n q hq.pos
    omega
  rw [h4] at h3
  exact hq.one_lt.ne' (Nat.dvd_one.1 h3)

lemma injIcc {q a : ℕ} (ha : a < q) :
    Set.InjOn (fun i : ℕ => (i : ZMod q)) ↑(Finset.Icc 1 a) := by
  intro x hx y hy hxy
  simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
  have h : (x : ZMod q) = y := hxy
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact h

lemma G_succ {n : ℕ} (hn : 1 ≤ n) : G n (n + 1) = 1 := by
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro q hq hdvd
  rw [gcd_dvd_iff] at hdvd
  by_cases hqM : q ≤ n + 1
  · exact not_small hq hn hdvd hqM
  haveI := Fact.mk hq
  have hS : ∀ x ∈ (Finset.Icc 1 (n + 1)).image (fun i : ℕ => (i : ZMod q)), x ^ n = 1 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_Icc] at hi
    rcases Nat.lt_or_ge i 2 with h | h
    · have : i = 1 := by omega
      subst this; simp
    · exact (dvd_iff (by omega)).1 (hdvd i h hi.2)
  have hc := roots_le (by omega) _ hS
  rw [Finset.card_image_of_injOn (injIcc (by omega)), Nat.card_Icc] at hc
  omega

lemma G_comp {n : ℕ} (hn : 2 < n) (hp : ¬ (n + 1).Prime) : G n n = 1 := by
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro q hq hdvd
  rw [gcd_dvd_iff] at hdvd
  by_cases hqM : q ≤ n
  · exact not_small hq (by omega) hdvd hqM
  have hq1 : q ≠ n + 1 := fun h => hp (h ▸ hq)
  have hb1 : 1 ≤ (n + 2) / 2 ∧ (n + 2) / 2 ≤ n := by omega
  have h2b : n + 1 ≤ 2 * ((n + 2) / 2) ∧ 2 * ((n + 2) / 2) < q := by
    refine ⟨by omega, ?_⟩
    rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
    · have : q ≠ n + 2 := by
        intro h
        have := hq.eq_one_or_self_of_dvd 2 ⟨t + 1, by omega⟩
        omega
      omega
    · omega
  haveI := Fact.mk hq
  have hroot : ∀ i, 1 ≤ i → i ≤ n → ((i : ZMod q)) ^ n = 1 := fun i h1 h2 => by
    rcases Nat.lt_or_ge i 2 with h | h
    · have : i = 1 := by omega
      subst this; simp
    · exact (dvd_iff (by omega)).1 (hdvd i h h2)
  have hS : ∀ x ∈ insert (((2 * ((n + 2) / 2) : ℕ)) : ZMod q)
      ((Finset.Icc 1 n).image (fun i : ℕ => (i : ZMod q))), x ^ n = 1 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [Nat.cast_mul, mul_pow, hroot 2 (by omega) (by omega), hroot _ hb1.1 hb1.2, one_mul]
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_Icc] at hi
      exact hroot i hi.1 hi.2
  have hc := roots_le (by omega) _ hS
  have hnot : (((2 * ((n + 2) / 2) : ℕ)) : ZMod q) ∉
      (Finset.Icc 1 n).image (fun i : ℕ => (i : ZMod q)) := by
    intro h
    obtain ⟨i, hi, hi'⟩ := Finset.mem_image.1 h
    rw [Finset.mem_Icc] at hi
    have h' : (i : ZMod q) = ((2 * ((n + 2) / 2) : ℕ) : ZMod q) := hi'
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h'
    omega
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn (injIcc (by omega)),
    Nat.card_Icc] at hc
  omega

theorem solution : type_of% @Erdos770.Nat.Prime.h_eq_add_one := by
  intro n hn
  have hmemS : ∀ M : ℕ, 2 < M → G n M = 1 → (M : ℕ∞) ∈ {m : ℕ∞ | 2 < m ∧
      ((Finset.Icc 2 m.toNat).image fun i => (i ^ n - 1)).gcd id = 1} := by
    intro M h1 h2
    refine ⟨by exact_mod_cast h1, ?_⟩
    rw [ENat.toNat_coe]
    exact h2
  unfold Erdos770.h
  constructor
  · intro h
    by_contra hp
    have := sInf_le (hmemS n hn (G_comp hn hp))
    rw [h] at this
    norm_cast at this
    omega
  · intro hp
    apply le_antisymm
    · have := sInf_le (hmemS (n + 1) (by omega) (G_succ (by omega)))
      exact_mod_cast this
    · apply le_sInf
      rintro m ⟨hm2, hmG⟩
      by_contra hlt
      push_neg at hlt
      obtain ⟨M, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
      rw [ENat.toNat_coe] at hmG
      have hM2 : 2 < M := by exact_mod_cast hm2
      have hMn : M ≤ n := by
        have : (M : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast hlt
        norm_cast at this
        omega
      have hdv : (n + 1) ∣ G n M := by
        rw [gcd_dvd_iff]
        intro i h1 h2
        haveI := Fact.mk hp
        rw [dvd_iff (by omega)]
        have hne0 : ((i : ZMod (n + 1))) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro h
          have := Nat.le_of_dvd (by omega) h
          omega
        have := ZMod.pow_card_sub_one_eq_one hne0
        simpa using this
      have hG : G n M = 1 := hmG
      rw [hG] at hdv
      have := Nat.dvd_one.1 hdv
      omega
end Submission
