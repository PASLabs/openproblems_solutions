import FormalConjectures.ErdosProblems.«295»
namespace Submission

lemma egypt : ∀ p : ℕ, ∀ r : ℚ, 0 ≤ r → r ≤ 1 → r.num.toNat ≤ p →
    ∃ D : Finset ℕ, (∀ d ∈ D, 1 / r ≤ d) ∧ ∑ d ∈ D, (1 / d : ℚ) = r := by
  intro p
  induction p with
  | zero =>
    intro r hr0 _ hp
    have : r = 0 := by
      rcases hr0.eq_or_lt with h | h
      · exact h.symm
      · have := Rat.num_pos.2 h; omega
    exact ⟨∅, by simp, by simp [this]⟩
  | succ p ih =>
    intro x hx0 hx1 hp
    rcases hx0.eq_or_lt with hx | hx
    · exact ⟨∅, by simp, by simp [← hx]⟩
    set n := ⌈1 / x⌉₊ with hn
    have hn1 : 1 / x ≤ (n : ℚ) := Nat.le_ceil _
    have hn3 : (n : ℚ) < 1 / x + 1 := Nat.ceil_lt_add_one (by positivity)
    have hnpos : (0 : ℚ) < n := lt_of_lt_of_le (by positivity) hn1
    have h1 : (n : ℚ) * x < 1 + x := by
      have := mul_lt_mul_of_pos_right hn3 hx
      rwa [add_mul, one_div_mul_cancel hx.ne', one_mul] at this
    set y := x - 1 / (n : ℚ) with hy
    have hy0 : 0 ≤ y := by
      have := (one_div_le hnpos hx).2 hn1
      simp only [hy]; linarith
    have hyn : y * n = x * n - 1 := by simp only [hy]; field_simp
    have hy1 : y < 1 / n := by
      rw [lt_div_iff₀ hnpos]; linarith
    have hyx : y ≤ x := by
      have : (0 : ℚ) < 1 / n := by positivity
      simp only [hy]; linarith
    rcases hy0.eq_or_lt with h0 | hpos
    · refine ⟨{n}, by simpa using hn1, ?_⟩
      simp only [Finset.sum_singleton]
      linarith
    · have hden : (0 : ℚ) < x.den := by exact_mod_cast x.pos
      have hxnd : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
      have hyM : y = ((x.num * n - x.den : ℤ) : ℚ) / ((x.den * n : ℤ) : ℚ) := by
        push_cast
        rw [hxnd, hy]
        field_simp
      have hMq : ((x.num * n - x.den : ℤ) : ℚ) = y * (x.den * n) := by
        rw [hyM]; push_cast; field_simp
      have hMpos : 0 < x.num * n - x.den := by
        have : (0 : ℚ) < ((x.num * n - x.den : ℤ) : ℚ) := by rw [hMq]; positivity
        exact_mod_cast this
      have hMlt : x.num * n - x.den < x.num := by
        have : ((x.num * n - x.den : ℤ) : ℚ) < x.num := by
          push_cast
          rw [hxnd]
          nlinarith [mul_lt_mul_of_pos_left h1 hden]
        exact_mod_cast this
      have hdvd := Rat.num_dvd (x.num * n - x.den) (b := (x.den * n : ℤ))
        (by have : (0 : ℤ) < x.den * n := by
              have : (0 : ℤ) < n := by exact_mod_cast hnpos
              positivity
            exact this.ne')
      rw [Rat.divInt_eq_div, ← hyM] at hdvd
      have hle := Int.le_of_dvd hMpos hdvd
      have hynum := Rat.num_pos.2 hpos
      have hp' : y.num.toNat ≤ p := by omega
      obtain ⟨D, hD, hsum⟩ := ih y hpos.le (le_trans hyx hx1) hp'
      have hgt : (n : ℚ) < 1 / y := by
        rw [lt_one_div hnpos hpos]; exact hy1
      have hnD : n ∉ D := fun h => lt_irrefl _ (lt_of_lt_of_le hgt (hD n h))
      refine ⟨insert n D, ?_, ?_⟩
      · intro d hd
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact hn1
        · exact le_trans hn1 (le_trans hgt.le (hD d hd))
      · rw [Finset.sum_insert hnD, hsum]
        simp only [hy]; ring

lemma half (a : ℕ) (ha : 1 ≤ a) : (1 / 2 : ℚ) ≤ ∑ k ∈ Finset.Ico a (2 * a), (1 / k : ℚ) := by
  have h := Finset.card_nsmul_le_sum (Finset.Ico a (2 * a)) (fun k : ℕ => (1 / k : ℚ))
    (1 / (2 * a : ℚ)) (by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
      apply one_div_le_one_div_of_le this
      exact_mod_cast hk.2.le)
  rw [Nat.card_Ico, nsmul_eq_mul, show 2 * a - a = a by omega] at h
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  calc (1 / 2 : ℚ) = (a : ℚ) * (1 / (2 * a)) := by field_simp
    _ ≤ _ := h

theorem solution : type_of% @Erdos295.exists_k := by
  classical
  intro N
  set N0 := N + 2 with hN0
  have hex : ∃ M', (1 : ℚ) ≤ ∑ k ∈ Finset.Ico N0 M', (1 / k : ℚ) := by
    refine ⟨2 * (2 * N0), ?_⟩
    rw [← Finset.sum_Ico_consecutive _ (show N0 ≤ 2 * N0 by omega) (by omega)]
    have := half N0 (by omega)
    have := half (2 * N0) (by omega)
    linarith
  set M' := Nat.find hex with hM'
  have hM'1 : (1 : ℚ) ≤ ∑ k ∈ Finset.Ico N0 M', (1 / k : ℚ) := Nat.find_spec hex
  have hbig : N0 + 2 ≤ M' := by
    by_contra hc
    push_neg at hc
    have hsub : Finset.Ico N0 M' ⊆ {N0} := by
      intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_singleton]; omega
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
      (f := fun k : ℕ => (1 / k : ℚ))
    rw [Finset.sum_singleton] at this
    have : (1 / N0 : ℚ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < N0 by omega)
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M' = M + 1 := ⟨M' - 1, by omega⟩
  have hlt : ∑ k ∈ Finset.Ico N0 M, (1 / k : ℚ) < 1 :=
    not_le.1 (Nat.find_min hex (show M < M' by omega))
  rw [hM, Finset.sum_Ico_succ_top (by omega)] at hM'1
  set r := 1 - ∑ k ∈ Finset.Ico N0 M, (1 / k : ℚ) with hr
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  have hr0 : 0 < r := by linarith
  have hrM : r ≤ 1 / M := by linarith
  have hr1 : r ≤ 1 := by
    have : (1 / M : ℚ) ≤ 1 := by
      rw [div_le_one hMpos]; exact_mod_cast (show 1 ≤ M by omega)
    linarith
  obtain ⟨D, hD, hDsum⟩ := egypt r.num.toNat r hr0.le hr1 le_rfl
  have hDM : ∀ d ∈ D, M ≤ d := by
    intro d hd
    have h1 := hD d hd
    have h2 : (M : ℚ) ≤ 1 / r := by
      rw [le_one_div hMpos hr0]; exact hrM
    exact_mod_cast le_trans h2 h1
  have hdisj : Disjoint (Finset.Ico N0 M) D := by
    rw [Finset.disjoint_left]
    intro k hk hkD
    have := hDM k hkD
    rw [Finset.mem_Ico] at hk
    omega
  set S := Finset.Ico N0 M ∪ D with hS
  have hSsum : ∑ s ∈ S, (1 / s : ℚ) = 1 := by
    rw [hS, Finset.sum_union hdisj, hDsum, hr]; ring
  have hSN : ∀ s ∈ S, N ≤ s := by
    intro s hs
    rcases Finset.mem_union.1 hs with h | h
    · rw [Finset.mem_Ico] at h; omega
    · have := hDM s h; omega
  refine ⟨S.card, fun i => S.orderEmbOfFin rfl i, fun i => hSN _ (Finset.orderEmbOfFin_mem S rfl i),
    (S.orderEmbOfFin rfl).strictMono, ?_⟩
  have hR : ∑ s ∈ S, (1 / (s : ℝ)) = 1 := by
    have := congrArg (Rat.cast : ℚ → ℝ) hSsum
    push_cast at this
    exact this
  calc ∑ i, (1 / ((S.orderEmbOfFin rfl i : ℕ) : ℝ))
      = ∑ s ∈ Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding, (1 / (s : ℝ)) :=
        (Finset.sum_map Finset.univ (S.orderEmbOfFin rfl).toEmbedding (fun s : ℕ => 1 / (s : ℝ))).symm
    _ = ∑ s ∈ S, (1 / (s : ℝ)) := by rw [Finset.map_orderEmbOfFin_univ]
    _ = 1 := hR
end Submission
