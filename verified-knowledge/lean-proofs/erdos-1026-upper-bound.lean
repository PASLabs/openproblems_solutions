import FormalConjectures.ErdosProblems.«1026»
namespace Submission

open Filter

abbrev gg (k i : ℕ) : ℕ := k * (i / k) + (k - 1 - i % k)

lemma gg_same_block (k i j : ℕ) (hk : 0 < k) (h : i < j) (hq : i / k = j / k) :
    gg k j < gg k i := by
  have h1 := Nat.div_add_mod i k
  have h2 := Nat.div_add_mod j k
  have h3 := Nat.mod_lt i hk
  have h4 := Nat.mod_lt j hk
  unfold gg
  rw [← hq] at h2 ⊢
  generalize k * (i / k) = P at *
  generalize i % k = a at *
  generalize j % k = b at *
  omega

lemma gg_same_mod (k i j : ℕ) (hk : 0 < k) (h : i < j) (hr : i % k = j % k) :
    gg k i < gg k j := by
  have h1 := Nat.div_add_mod i k
  have h2 := Nat.div_add_mod j k
  have h3 := Nat.mod_lt i hk
  have hlt : k * (i / k) < k * (j / k) := by omega
  have hq : i / k < j / k := Nat.lt_of_mul_lt_mul_left hlt
  have hle : k * (i / k) + k ≤ k * (j / k) := by
    have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at this; exact this
  unfold gg
  rw [← hr]
  omega

lemma gg_inj (k i j : ℕ) (hk : 0 < k) (h : gg k i = gg k j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · by_cases hq : i / k = j / k
    · exact absurd h (Nat.ne_of_gt (gg_same_block k i j hk hij hq))
    · exfalso
      have h1 := Nat.div_add_mod i k
      have h2 := Nat.div_add_mod j k
      have h3 := Nat.mod_lt i hk
      have h4 := Nat.mod_lt j hk
      have hqq : i / k < j / k := lt_of_le_of_ne (Nat.div_le_div_right hij.le) hq
      have hle : k * (i / k) + k ≤ k * (j / k) := by
        have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hqq)
        rw [Nat.mul_succ] at this; exact this
      unfold gg at h
      omega
  · exact hij
  · by_cases hq : j / k = i / k
    · exact absurd h (gg_same_block k j i hk hij hq).ne
    · exfalso
      have h1 := Nat.div_add_mod i k
      have h2 := Nat.div_add_mod j k
      have h3 := Nat.mod_lt i hk
      have h4 := Nat.mod_lt j hk
      have hqq : j / k < i / k := lt_of_le_of_ne (Nat.div_le_div_right hij.le) hq
      have hle : k * (j / k) + k ≤ k * (i / k) := by
        have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hqq)
        rw [Nat.mul_succ] at this; exact this
      unfold gg at h
      omega

lemma gg_le (k i : ℕ) (hk : 0 < k) (hi : i < k * k) : gg k i ≤ k * k := by
  have hq : i / k < k := Nat.div_lt_of_lt_mul hi
  have hle : k * (i / k) + k ≤ k * k := by
    have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at this; exact this
  unfold gg
  omega

theorem solution : type_of% @Erdos1026.erdos_1026.variants.upper_bound := by
  intro c hc
  by_contra hlt
  push_neg at hlt
  set ε : ℝ := (c - 1) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc ε hεpos)
  set k : ℕ := N + 1 with hkdef
  have hk : 0 < k := Nat.succ_pos N
  have hkN : N ≤ k * k := by nlinarith
  set d : ℝ := c - ε - 1 with hd
  have hdpos : 0 < d := by rw [hd, hε]; linarith
  set M : ℝ := (k : ℝ) * k / d + 1 with hM
  have hMpos : 0 < M := by rw [hM]; positivity
  let x : Fin (k * k) → ℝ := fun i => M + (gg k i : ℝ)
  have hinj : Function.Injective x := by
    intro i j hij
    simp only [x, add_right_inj, Nat.cast_inj] at hij
    exact Fin.ext (gg_inj k i j hk hij)
  have hpos : ∀ i, 0 < x i := fun i => by
    simp only [x]; positivity
  obtain ⟨S, ⟨I, hmono, rfl⟩, hS⟩ := hN (k * k) hkN x hinj hpos
  -- card bound
  have hcard : I.card ≤ k := by
    rcases hmono with hm | ha
    · have : Set.InjOn (fun i : Fin (k * k) => (i : ℕ) / k) I := by
        intro i hi j hj hij
        simp only at hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have h1 := hm hi hj h.le
          have h2 := gg_same_block k i j hk h hij
          simp only [x] at h1
          have : (gg k i : ℝ) ≤ gg k j := by linarith
          exact absurd (by exact_mod_cast this) (not_le.mpr h2)
        · have h1 := hm hj hi h.le
          have h2 := gg_same_block k j i hk h hij.symm
          simp only [x] at h1
          have : (gg k j : ℝ) ≤ gg k i := by linarith
          exact absurd (by exact_mod_cast this) (not_le.mpr h2)
      have hmaps : ∀ i ∈ I, (fun i : Fin (k * k) => (i : ℕ) / k) i ∈ Finset.range k := by
        intro i _
        simp only [Finset.mem_range]
        exact Nat.div_lt_of_lt_mul i.2
      simpa using Finset.card_le_card_of_injOn _ hmaps this
    · have : Set.InjOn (fun i : Fin (k * k) => (i : ℕ) % k) I := by
        intro i hi j hj hij
        simp only at hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have h1 := ha hi hj h.le
          have h2 := gg_same_mod k i j hk h hij
          simp only [x] at h1
          have : (gg k j : ℝ) ≤ gg k i := by linarith
          exact absurd (by exact_mod_cast this) (not_le.mpr h2)
        · have h1 := ha hj hi h.le
          have h2 := gg_same_mod k j i hk h hij.symm
          simp only [x] at h1
          have : (gg k i : ℝ) ≤ gg k j := by linarith
          exact absurd (by exact_mod_cast this) (not_le.mpr h2)
      have hmaps : ∀ i ∈ I, (fun i : Fin (k * k) => (i : ℕ) % k) i ∈ Finset.range k := by
        intro i _
        simp only [Finset.mem_range]
        exact Nat.mod_lt _ hk
      simpa using Finset.card_le_card_of_injOn _ hmaps this
  -- upper bound on S
  have hSle : ∑ i ∈ I, x i ≤ (k : ℝ) * (M + k * k) := by
    have : ∀ i ∈ I, x i ≤ M + k * k := by
      intro i _
      simp only [x]
      have := gg_le k i hk i.2
      have : (gg k i : ℝ) ≤ (k : ℝ) * k := by exact_mod_cast this
      linarith
    calc ∑ i ∈ I, x i ≤ ∑ _i ∈ I, (M + k * k) := Finset.sum_le_sum this
      _ = I.card * (M + k * k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * (M + k * k) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hcard
  -- lower bound on total
  have hT : (k : ℝ) * k * M ≤ ∑ i, x i := by
    have : ∀ i ∈ (Finset.univ : Finset (Fin (k * k))), M ≤ x i := by
      intro i _; simp only [x]; have : (0:ℝ) ≤ gg k i := by positivity
      linarith
    calc (k : ℝ) * k * M = ∑ _i : Fin (k * k), M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ i, x i := Finset.sum_le_sum this
  have hsqrt : Real.sqrt ((k * k : ℕ) : ℝ) = k := by
    push_cast; exact Real.sqrt_mul_self (by positivity)
  rw [hsqrt] at hS
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hce : 0 < c - ε := by linarith
  have h1 : (c - ε) * k * M ≤ (c - ε) / k * ∑ i, x i := by
    calc (c - ε) * k * M = (c - ε) / k * (k * k * M) := by field_simp
      _ ≤ (c - ε) / k * ∑ i, x i := by
        apply mul_le_mul_of_nonneg_left hT (by positivity)
  have h2 : (c - ε) * k * M ≤ k * (M + k * k) := by linarith
  have h3 : (c - ε) * M ≤ M + k * k := by
    have := (mul_le_mul_iff_of_pos_left hkpos).mp (by nlinarith [h2] : k * ((c - ε) * M) ≤ k * (M + k * k))
    exact this
  have h4 : d * M = k * k + d := by rw [hM]; field_simp
  have : c - ε = 1 + d := by rw [hd]; ring
  rw [this] at h3
  nlinarith

end Submission
