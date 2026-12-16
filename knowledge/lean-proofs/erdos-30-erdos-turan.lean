import FormalConjectures.ErdosProblems.«30»
namespace Submission

open Erdos30

private lemma two_mul_sum_range_succ (m : ℕ) :
    2 * ∑ r ∈ Finset.range m, ((r : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, mul_add, ihm]
    push_cast
    ring

private lemma two_mul_sum_ge_of_pos : ∀ n : ℕ, ∀ D : Finset ℕ,
    D.card = n → (∀ d ∈ D, 1 ≤ d) → n * (n + 1) ≤ 2 * ∑ d ∈ D, d := by
  intro n
  induction n with
  | zero =>
    intro D hD _
    simp [Finset.card_eq_zero.mp hD]
  | succ n ihn =>
    intro D hD hpos
    have hne : D.Nonempty := Finset.card_pos.mp (by omega)
    let dmax := D.max' hne
    have hdmax_mem : dmax ∈ D := Finset.max'_mem D hne
    have hsub : D ⊆ Finset.Icc 1 dmax := fun d hd =>
      Finset.mem_Icc.mpr ⟨hpos d hd, Finset.le_max' D d hd⟩
    have hle_dmax : n + 1 ≤ dmax := by
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Icc, hD] at hc
      omega
    have hD' : (D.erase dmax).card = n := by
      rw [Finset.card_erase_of_mem hdmax_mem, hD]
      omega
    have hih := ihn (D.erase dmax) hD' fun d hd => hpos d (Finset.mem_of_mem_erase hd)
    have hsum : ∑ d ∈ D, d = (∑ d ∈ D.erase dmax, d) + dmax := by
      rw [← Finset.add_sum_erase D (fun d => d) hdmax_mem, add_comm]
    have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [hsum, hmul]
    omega

private lemma lindstrom_finset (N : ℕ) (A : Finset ℕ)
    (hS : IsSidon (A : Set ℕ)) (hA : A ⊆ Finset.Icc 1 N) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  set k := A.card
  rcases le_or_gt k 1 with hk1 | hk2
  · have hk_real : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
    have h1 : 0 ≤ (N : ℝ).sqrt := Real.sqrt_nonneg _
    have h2 : 0 ≤ (N : ℝ) ^ (4⁻¹ : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    linarith
  · have hN2 : 2 ≤ N := by
      have hIcc := Finset.card_le_card hA
      rw [Nat.card_Icc] at hIcc
      omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    set qN : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
    set rN : ℝ := (N : ℝ).sqrt
    have hqN_pos : 0 < qN := Real.rpow_pos_of_pos hN_pos _
    have hrN_sq : rN ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have hqN_sq : qN ^ 2 = rN := by
      dsimp only [qN, rN]
      rw [sq, ← Real.rpow_add hN_pos, Real.sqrt_eq_rpow]
      norm_num
    let m : ℕ := Nat.ceil qN
    have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr hqN_pos
    have hm_lb : qN ≤ (m : ℝ) := Nat.le_ceil qN
    have hm_ub : (m : ℝ) < qN + 1 := Nat.ceil_lt_add_one hqN_pos.le
    rcases le_or_gt k m with hkm | hmk
    · have hk_real : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      have h1 : 0 ≤ rN := Real.sqrt_nonneg _
      linarith
    · let a : Fin k ↪o ℕ := A.orderEmbOfFin rfl
      have ha_mem : ∀ i : Fin k, a i ∈ A := fun i => Finset.orderEmbOfFin_mem A rfl i
      have ha_bounds : ∀ i : Fin k, 1 ≤ a i ∧ a i ≤ N := fun i =>
        Finset.mem_Icc.mp (hA (ha_mem i))
      let aVal : ℕ → ℕ := fun i => if hi : i < k then a ⟨i, hi⟩ else 0
      have haVal_mem : ∀ i, i < k → aVal i ∈ A := fun i hi => by
        simp only [aVal, dif_pos hi]
        exact ha_mem ⟨i, hi⟩
      have haVal_bounds : ∀ i, i < k → 1 ≤ aVal i ∧ aVal i ≤ N := fun i hi => by
        simp only [aVal, dif_pos hi]
        exact ha_bounds ⟨i, hi⟩
      have haVal_strict : ∀ i j, i < j → j < k → aVal i < aVal j := fun i j hij hjk => by
        simp only [aVal, dif_pos (lt_trans hij hjk), dif_pos hjk]
        exact a.strictMono (Fin.mk_lt_mk.mpr hij)
      have haVal_inj : ∀ i j, i < k → j < k → aVal i = aVal j → i = j := fun i j hi hj heq => by
        simp only [aVal, dif_pos hi, dif_pos hj] at heq
        exact congrArg Fin.val (a.injective heq)
      let P : Finset (ℕ × ℕ) :=
        (Finset.range m).biUnion fun r => (Finset.range (k - (r + 1))).image fun i => (i, r + 1)
      have hP_disj : Set.PairwiseDisjoint (Finset.range m : Set ℕ)
          fun r => (Finset.range (k - (r + 1))).image fun i => (i, r + 1) := by
        intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hp₂
        exact hne (by have := congrArg Prod.snd heq; omega)
      have hP_card_nat : P.card = ∑ r ∈ Finset.range m, (k - (r + 1)) := by
        rw [Finset.card_biUnion hP_disj]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_range]
      have hP_card_real : 2 * (P.card : ℝ) = 2 * (m : ℝ) * (k : ℝ) - (m : ℝ) * ((m : ℝ) + 1) := by
        rw [hP_card_nat, Nat.cast_sum]
        have hsub : ∀ r ∈ Finset.range m, ((k - (r + 1) : ℕ) : ℝ) = (k : ℝ) - ((r : ℝ) + 1) := by
          intro r hr
          rw [Finset.mem_range] at hr
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_sub, two_mul_sum_range_succ]
        ring
      have hP_mem : ∀ p ∈ P, 1 ≤ p.2 ∧ p.2 ≤ m ∧ p.1 + p.2 < k := by
        intro p hp
        obtain ⟨r, hr, hp_img⟩ := Finset.mem_biUnion.mp hp
        rw [Finset.mem_range] at hr
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp_img
        rw [Finset.mem_range] at hi
        omega
      let f : ℕ × ℕ → ℕ := fun p => aVal (p.1 + p.2) - aVal p.1
      have hf_inj : Set.InjOn f (P : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have h1 := hP_mem p₁ (Finset.mem_coe.mp hp₁)
        have h2 := hP_mem p₂ (Finset.mem_coe.mp hp₂)
        have hlt₁ : aVal p₁.1 < aVal (p₁.1 + p₁.2) :=
          haVal_strict p₁.1 (p₁.1 + p₁.2) (by omega) h1.2.2
        have hlt₂ : aVal p₂.1 < aVal (p₂.1 + p₂.2) :=
          haVal_strict p₂.1 (p₂.1 + p₂.2) (by omega) h2.2.2
        have heq_pairs := Finset.IsSidon.eq_of_tsub hS
          (haVal_mem (p₁.1 + p₁.2) h1.2.2) (haVal_mem p₁.1 (by omega))
          (haVal_mem (p₂.1 + p₂.2) h2.2.2) (haVal_mem p₂.1 (by omega))
          hlt₁ hlt₂ heq
        have hi_eq : p₁.1 = p₂.1 := haVal_inj p₁.1 p₂.1 (by omega) (by omega) heq_pairs.2
        have hsum_eq : p₁.1 + p₁.2 = p₂.1 + p₂.2 :=
          haVal_inj (p₁.1 + p₁.2) (p₂.1 + p₂.2) h1.2.2 h2.2.2 heq_pairs.1
        exact Prod.ext hi_eq (by omega)
      have hf_pos : ∀ p ∈ P, 1 ≤ f p := by
        intro p hp
        have h1 := hP_mem p hp
        have hlt := haVal_strict p.1 (p.1 + p.2) (by omega) h1.2.2
        dsimp only [f]
        omega
      let D := P.image f
      have hD_card : D.card = P.card := Finset.card_image_of_injOn hf_inj
      have hD_pos : ∀ d ∈ D, 1 ≤ d := by
        intro d hd
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
        exact hf_pos p hp
      have hsum_eq : ∑ p ∈ P, f p = ∑ d ∈ D, d :=
        (Finset.sum_image (f := fun d : ℕ => d) fun p hp q hq h => hf_inj hp hq h).symm
      have h_lb_nat : P.card * (P.card + 1) ≤ 2 * ∑ p ∈ P, f p := by
        rw [hsum_eq]
        exact two_mul_sum_ge_of_pos P.card D hD_card hD_pos
      have hsum_P : ∑ p ∈ P, f p =
          ∑ r ∈ Finset.range m, ∑ i ∈ Finset.range (k - (r + 1)), f (i, r + 1) := by
        rw [Finset.sum_biUnion hP_disj]
        refine Finset.sum_congr rfl fun r _ => ?_
        exact Finset.sum_image fun i₁ _ i₂ _ h => congrArg Prod.fst h
      have h_inner_ub : ∀ r ∈ Finset.range m,
          ((∑ i ∈ Finset.range (k - (r + 1)), f (i, r + 1) : ℕ) : ℝ) ≤
            ((r : ℝ) + 1) * ((N : ℝ) - 1) := by
        intro r hr
        rw [Finset.mem_range] at hr
        let r' := r + 1
        have hr' : r' < k := by omega
        have hcast : ((∑ i ∈ Finset.range (k - r'), f (i, r') : ℕ) : ℝ) =
            ∑ i ∈ Finset.range (k - r'), ((aVal (i + r') : ℝ) - (aVal i : ℝ)) := by
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hlt := haVal_strict i (i + r') (by omega) (by omega)
          dsimp only [f]
          rw [Nat.cast_sub (le_of_lt hlt)]
        rw [hcast, Finset.sum_sub_distrib]
        have h1 : ∑ i ∈ Finset.range r', (aVal i : ℝ) +
            ∑ i ∈ Finset.range (k - r'), (aVal (i + r') : ℝ) =
            ∑ i ∈ Finset.range k, (aVal i : ℝ) := by
          have hshift : ∑ i ∈ Finset.range (k - r'), (aVal (i + r') : ℝ) =
              ∑ i ∈ Finset.range (k - r'), (aVal (r' + i) : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => by rw [add_comm]
          rw [hshift, ← Finset.sum_range_add (fun i => (aVal i : ℝ)) r' (k - r')]
          rw [show r' + (k - r') = k by omega]
        have h2 : ∑ i ∈ Finset.range (k - r'), (aVal i : ℝ) +
            ∑ j ∈ Finset.range r', (aVal (k - r' + j) : ℝ) =
            ∑ i ∈ Finset.range k, (aVal i : ℝ) := by
          rw [← Finset.sum_range_add (fun i => (aVal i : ℝ)) (k - r') r']
          rw [show (k - r') + r' = k by omega]
        have hdiff : ∑ i ∈ Finset.range (k - r'), (aVal (i + r') : ℝ) -
            ∑ i ∈ Finset.range (k - r'), (aVal i : ℝ) =
            ∑ j ∈ Finset.range r', (aVal (k - r' + j) : ℝ) -
            ∑ i ∈ Finset.range r', (aVal i : ℝ) := by
          linarith
        rw [hdiff]
        have htop : ∑ j ∈ Finset.range r', (aVal (k - r' + j) : ℝ) ≤ (r' : ℝ) * (N : ℝ) := by
          calc ∑ j ∈ Finset.range r', (aVal (k - r' + j) : ℝ)
              ≤ ∑ _ ∈ Finset.range r', (N : ℝ) := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [Finset.mem_range] at hj
                exact_mod_cast (haVal_bounds (k - r' + j) (by omega)).2
            _ = (r' : ℝ) * (N : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hbot : (r' : ℝ) ≤ ∑ i ∈ Finset.range r', (aVal i : ℝ) := by
          calc (r' : ℝ)
              = ∑ _ ∈ Finset.range r', (1 : ℝ) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            _ ≤ ∑ i ∈ Finset.range r', (aVal i : ℝ) := by
                refine Finset.sum_le_sum fun i hi => ?_
                rw [Finset.mem_range] at hi
                exact_mod_cast (haVal_bounds i (by omega)).1
        have hr'_cast : (r' : ℝ) = (r : ℝ) + 1 := by push_cast [r']; rfl
        rw [hr'_cast] at htop hbot
        linarith
      have h_ub_real : 2 * ((∑ p ∈ P, f p : ℕ) : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) * (N : ℝ) := by
        have h1 : ((∑ p ∈ P, f p : ℕ) : ℝ) ≤ ∑ r ∈ Finset.range m, ((r : ℝ) + 1) * ((N : ℝ) - 1) := by
          rw [hsum_P, Nat.cast_sum]
          exact Finset.sum_le_sum h_inner_ub
        have h2 : ∑ r ∈ Finset.range m, ((r : ℝ) + 1) * ((N : ℝ) - 1) =
            (∑ r ∈ Finset.range m, ((r : ℝ) + 1)) * ((N : ℝ) - 1) := by
          rw [Finset.sum_mul]
        have h3 : 2 * ((∑ p ∈ P, f p : ℕ) : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) * ((N : ℝ) - 1) := by
          calc 2 * ((∑ p ∈ P, f p : ℕ) : ℝ)
              ≤ 2 * ((∑ r ∈ Finset.range m, ((r : ℝ) + 1)) * ((N : ℝ) - 1)) := by
                linarith [h1, h2]
            _ = (2 * ∑ r ∈ Finset.range m, ((r : ℝ) + 1)) * ((N : ℝ) - 1) := by ring
            _ = (m : ℝ) * ((m : ℝ) + 1) * ((N : ℝ) - 1) := by rw [two_mul_sum_range_succ]
        have hm0 : 0 ≤ (m : ℝ) * ((m : ℝ) + 1) := by positivity
        nlinarith
      set S : ℝ := (P.card : ℝ)
      set M : ℝ := (m : ℝ)
      have hS_nonneg : 0 ≤ S := Nat.cast_nonneg _
      have h_lb_real : S * (S + 1) ≤ 2 * ((∑ p ∈ P, f p : ℕ) : ℝ) := by
        dsimp only [S]
        exact_mod_cast h_lb_nat
      have hS_sq : S ^ 2 ≤ M * (M + 1) * (N : ℝ) := by
        have : S ^ 2 ≤ S * (S + 1) := by nlinarith
        linarith
      have hM_pos : 0 < M := by
        dsimp only [M]
        exact_mod_cast hm_pos
      let rhs : ℝ := rN + rN / (2 * M)
      have hrhs_nonneg : 0 ≤ rhs := by dsimp only [rhs]; positivity
      have h_sq_le : ((k : ℝ) - (M + 1) / 2) ^ 2 ≤ rhs ^ 2 := by
        have hS_eq : M * ((k : ℝ) - (M + 1) / 2) = S := by
          have h2 : 2 * (M * ((k : ℝ) - (M + 1) / 2)) = 2 * S := by
            calc 2 * (M * ((k : ℝ) - (M + 1) / 2)) = 2 * M * (k : ℝ) - M * (M + 1) := by ring
              _ = 2 * S := hP_card_real.symm
          linarith
        have h1 : M ^ 2 * ((k : ℝ) - (M + 1) / 2) ^ 2 = S ^ 2 := by
          rw [← mul_pow, hS_eq]
        have h2 : M ^ 2 * rhs ^ 2 = M * (M + 1) * (N : ℝ) + (N : ℝ) / 4 := by
          have hM_ne : M ≠ 0 := ne_of_gt hM_pos
          have hmul : M * rhs = M * rN + rN / 2 := by
            dsimp only [rhs]; field_simp <;> ring
          rw [← mul_pow, hmul]
          calc (M * rN + rN / 2) ^ 2 = (M ^ 2 + M + 1 / 4) * rN ^ 2 := by ring
            _ = (M ^ 2 + M + 1 / 4) * (N : ℝ) := by rw [hrN_sq]
            _ = M * (M + 1) * (N : ℝ) + (N : ℝ) / 4 := by ring
        have h3 : M ^ 2 * ((k : ℝ) - (M + 1) / 2) ^ 2 ≤ M ^ 2 * rhs ^ 2 := by
          linarith [h1, h2, hS_sq, hN_pos]
        exact le_of_mul_le_mul_left h3 (sq_pos_of_pos hM_pos)
      have h_lin : (k : ℝ) - (M + 1) / 2 ≤ rhs := by nlinarith
      have h_rem1 : rN / (2 * M) ≤ qN / 2 := by
        rw [← hqN_sq, div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith [hm_lb, hqN_pos]
      have h_rem2 : (M + 1) / 2 < qN / 2 + 1 := by linarith [hm_ub]
      dsimp only [rhs] at h_lin
      linarith

private lemma lindstrom_bound (N : ℕ) :
    (h N : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  obtain ⟨B, hB, hBeq⟩ := Finset.exists_mem_eq_sup
    ((Finset.Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ))
    ⟨∅, by simp [IsSidon]⟩ Finset.card
  have hBmem := Finset.mem_filter.mp hB
  have hsub : B ⊆ Finset.Icc 1 N := Finset.mem_powerset.mp hBmem.1
  have hSid : IsSidon (B : Set ℕ) := hBmem.2
  have hh : Erdos30.h N = B.card := by
    rw [Erdos30.h, Finset.maxSidonSubsetCard, hBeq]
  rw [hh]
  exact lindstrom_finset N B hSid hsub

theorem solution : type_of% @Erdos30.erdos_30.variants.erdos_turan := by
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (4⁻¹ : ℝ) :=
    Real.one_le_rpow h1 (by norm_num)
  have hlind := lindstrom_bound N
  linarith

end Submission
