import FormalConjectures.Wikipedia.EswarathasanLevineConjecture
namespace Submission

open EswarathasanLevineConjecture

private lemma harmonic_eq_sum_Icc (n : ℕ) :
    harmonic n = ∑ k ∈ Finset.Icc 1 n, (k : ℚ)⁻¹ := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [harmonic_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos n)] <;>
      simp [one_div]

private lemma sum_sq_range_int (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, (k : ℤ) ^ 2 =
      (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma zmod_sum_sq_eq_zero {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ x : ZMod p, x ^ 2 = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsum : ∑ x : ZMod p, x ^ 2 = ∑ k ∈ Finset.range p, (k : ZMod p) ^ 2 := by
    symm
    refine Finset.sum_bij (fun k _ => (k : ZMod p)) ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.mem_univ _
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      rcases le_total a b with hle | hle
      · have h0 : ((b - a : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_sub hle, hab, sub_self]
        have hdvd : p ∣ b - a := (CharP.cast_eq_zero_iff (ZMod p) p (b - a)).mp h0
        have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      · have h0 : ((a - b : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_sub hle, hab, sub_self]
        have hdvd : p ∣ a - b := (CharP.cast_eq_zero_iff (ZMod p) p (a - b)).mp h0
        have hzero : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intro k _
      rfl
  rw [hsum]
  have hid := congr_arg (Int.cast : ℤ → ZMod p) (sum_sq_range_int p)
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_one, Int.cast_sum,
    Int.cast_pow, Int.cast_natCast, ZMod.natCast_self, zero_mul] at hid
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((6 : ℕ) : ZMod p) = 0 := by simpa using h0
    have hdvd : p ∣ 6 := (CharP.cast_eq_zero_iff (ZMod p) p 6).mp h0'
    have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases p
    · norm_num at hdvd
    · norm_num at hp
  exact (mul_eq_zero.mp hid).resolve_left h6

private lemma zmod_sum_Icc_inv_sq_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p) ^ 2)⁻¹ = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p) ^ 2)⁻¹ =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p), (x ^ 2)⁻¹ := by
    refine Finset.sum_bij (fun k _ => (k : ZMod p)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h0
      have hdvd : p ∣ k := (CharP.cast_eq_zero_iff (ZMod p) p k).mp h0
      have hle : p ≤ k := Nat.le_of_dvd hk.1 hdvd
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      rcases le_total a b with hle | hle
      · have h0 : ((b - a : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_sub hle, hab, sub_self]
        have hdvd : p ∣ b - a := (CharP.cast_eq_zero_iff (ZMod p) p (b - a)).mp h0
        have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      · have h0 : ((a - b : ℕ) : ZMod p) = 0 := by
          rw [Nat.cast_sub hle, hab, sub_self]
        have hdvd : p ∣ a - b := (CharP.cast_eq_zero_iff (ZMod p) p (a - b)).mp h0
        have hzero : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
    · intro x hx
      rw [Finset.mem_erase] at hx
      have hpos : 0 < x.val := by
        rcases Nat.eq_zero_or_pos x.val with h0 | hpos
        · exfalso
          apply hx.1
          rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero]
        · exact hpos
      exact ⟨x.val, Finset.mem_Icc.mpr ⟨hpos, Nat.le_pred_of_lt (ZMod.val_lt x)⟩,
        ZMod.natCast_zmod_val x⟩
    · intro k _
      rfl
  have h2 : ∑ x ∈ Finset.univ.erase (0 : ZMod p), (x ^ 2)⁻¹ =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ 2 := by
    refine Finset.sum_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨inv_ne_zero hx.1, Finset.mem_univ _⟩
    · intro a _ b _ hab
      exact inv_inj.mp hab
    · intro y hy
      rw [Finset.mem_erase] at hy
      exact ⟨y⁻¹, Finset.mem_erase.mpr ⟨inv_ne_zero hy.1, Finset.mem_univ _⟩, inv_inv y⟩
    · intro x _
      rw [inv_pow]
  have h3 : ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ 2 = ∑ x : ZMod p, x ^ 2 := by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) (fun x => x ^ 2)
      (Finset.mem_univ 0)
    simpa using hadd
  rw [h1, h2, h3, zmod_sum_sq_eq_zero hp hp5]

private def HasDivNum (p : ℕ) (q : ℚ) : Prop :=
  ∃ c d : ℤ, ¬ (p : ℤ) ∣ d ∧ q = ((p : ℤ) * c : ℚ) / (d : ℚ)

private lemma hasDivNum_zero {p : ℕ} (hp : p.Prime) : HasDivNum p 0 :=
  ⟨0, 1, by
    intro hd
    have hle : p ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd one_pos hd)
    exact absurd hle (by linarith [hp.two_le]),
    by simp⟩

private lemma hasDivNum_add {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : HasDivNum p q₁) (h₂ : HasDivNum p q₂) : HasDivNum p (q₁ + q₂) := by
  rcases h₁ with ⟨c₁, d₁, hd₁, rfl⟩
  rcases h₂ with ⟨c₂, d₂, hd₂, rfl⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd₁0 : (d₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h => hd₁ (h ▸ dvd_zero _))
  have hd₂0 : (d₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h => hd₂ (h ▸ dvd_zero _))
  refine ⟨c₁ * d₂ + c₂ * d₁, d₁ * d₂, ?_, ?_⟩
  · intro hd
    rcases hp_int.dvd_or_dvd hd with h | h
    · exact hd₁ h
    · exact hd₂ h
  · push_cast
    field_simp [hd₁0, hd₂0] <;> ring

private lemma hasDivNum_sum {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime) (s : Finset α)
    (f : α → ℚ) (hf : ∀ x ∈ s, HasDivNum p (f x)) :
    HasDivNum p (∑ x ∈ s, f x) := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDivNum_zero hp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasDivNum_add hp (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma hasDivNum_dvd_num {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : HasDivNum p q) :
    (p : ℤ) ∣ q.num := by
  rcases hq with ⟨c, d, hd, hqeq⟩
  have hd0 : d ≠ 0 := fun h => hd (h ▸ dvd_zero _)
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hdq0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
  have hrat : (q.num : ℚ) / (q.den : ℚ) = ((p : ℤ) * c : ℚ) / (d : ℚ) := by
    rw [Rat.num_div_den, hqeq]
  rw [div_eq_div_iff hden0 hdq0] at hrat
  have hint : q.num * d = (p : ℤ) * c * (q.den : ℤ) := by exact_mod_cast hrat
  have hdvd : (p : ℤ) ∣ q.num * d := by
    rw [hint]
    exact ⟨c * (q.den : ℤ), by ring⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact (hp_int.dvd_or_dvd hdvd).resolve_right hd

private lemma wolstenholme_rat {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ c d : ℤ, ¬ (p : ℤ) ∣ d ∧
      harmonic (p - 1) = ((p : ℤ) ^ 2 * c : ℚ) / (d : ℚ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let D : ℕ := (Nat.factorial (p - 1)) ^ 2
  have hp_not_dvd_fact : ¬ p ∣ Nat.factorial (p - 1) := by
    intro h
    have hle : p ≤ p - 1 := (hp.dvd_factorial.mp h)
    omega
  have hp_not_dvd_D : ¬ p ∣ D := by
    intro h
    dsimp only [D] at h
    rw [sq] at h
    rcases hp.dvd_mul.mp h with h1 | h1 <;> exact hp_not_dvd_fact h1
  have hD_pos : 0 < D := pow_pos (Nat.factorial_pos _) 2
  let m : ℕ → ℕ := fun k => D / (k * (p - k))
  have hm_mul : ∀ k ∈ Finset.Icc 1 (p - 1), m k * (k * (p - k)) = D := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hd1 : k ∣ Nat.factorial (p - 1) := Nat.dvd_factorial hk.1 hk.2
    have hd2 : p - k ∣ Nat.factorial (p - 1) := Nat.dvd_factorial (by omega) (by omega)
    have hd : k * (p - k) ∣ D := by
      simpa [D, sq] using mul_dvd_mul hd1 hd2
    exact Nat.div_mul_cancel hd
  have hsum_inv_prod :
      ∑ k ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((k : ℚ) * ((p - k : ℕ) : ℚ)) =
        ((∑ k ∈ Finset.Icc 1 (p - 1), (m k : ℤ)) : ℚ) / (D : ℚ) := by
    have hterm : ∀ k ∈ Finset.Icc 1 (p - 1),
        (1 : ℚ) / ((k : ℚ) * ((p - k : ℕ) : ℚ)) = (m k : ℚ) / (D : ℚ) := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpk0 : ((p - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      rw [div_eq_div_iff (mul_ne_zero hk0 hpk0) hD0, one_mul]
      have hnat : D = m k * (k * (p - k)) := (hm_mul k hk).symm
      exact_mod_cast hnat
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    push_cast
    rfl
  have hdvd_sum : (p : ℤ) ∣ ∑ k ∈ Finset.Icc 1 (p - 1), (m k : ℤ) := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    push_cast
    have hterm_zmod : ∀ k ∈ Finset.Icc 1 (p - 1),
        (m k : ZMod p) = -(D : ZMod p) * ((k : ZMod p) ^ 2)⁻¹ := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hmul := congr_arg (Nat.cast : ℕ → ZMod p) (hm_mul k hk)
      push_cast at hmul
      have hpk : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        have hadd : p - k + k = p := Nat.sub_add_cancel (by omega)
        have hadd' := congr_arg (Nat.cast : ℕ → ZMod p) hadd
        push_cast at hadd'
        rw [ZMod.natCast_self] at hadd'
        exact eq_neg_of_add_eq_zero_left hadd'
      rw [hpk] at hmul
      have hk_ne : (k : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ k := (CharP.cast_eq_zero_iff (ZMod p) p k).mp h0
        have hle : p ≤ k := Nat.le_of_dvd hk'.1 hdvd
        omega
      have hk2_ne : (k : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hk_ne
      calc (m k : ZMod p)
          = (m k : ZMod p) * ((k : ZMod p) ^ 2 * ((k : ZMod p) ^ 2)⁻¹) := by
            rw [mul_inv_cancel₀ hk2_ne, mul_one]
        _ = (m k : ZMod p) * ((k : ZMod p) * -(k : ZMod p)) * (-((k : ZMod p) ^ 2)⁻¹) := by
            ring
        _ = (D : ZMod p) * (-((k : ZMod p) ^ 2)⁻¹) := by rw [hmul]
        _ = -(D : ZMod p) * ((k : ZMod p) ^ 2)⁻¹ := by ring
    rw [Finset.sum_congr rfl hterm_zmod, ← Finset.mul_sum,
      zmod_sum_Icc_inv_sq_eq_zero hp hp5, mul_zero]
  rcases hdvd_sum with ⟨c, hc⟩
  have htwice : 2 * harmonic (p - 1) =
      (p : ℚ) * ∑ k ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((k : ℚ) * ((p - k : ℕ) : ℚ)) := by
    have hflip : harmonic (p - 1) = ∑ k ∈ Finset.Icc 1 (p - 1), ((p - k : ℕ) : ℚ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      symm
      refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro a ha b hb hab
        rw [Finset.mem_Icc] at ha hb
        omega
      · intro b hb
        rw [Finset.mem_Icc] at hb
        exact ⟨p - b, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro k _
        rfl
    calc 2 * harmonic (p - 1)
        = harmonic (p - 1) + harmonic (p - 1) := by ring
      _ = ∑ k ∈ Finset.Icc 1 (p - 1), (k : ℚ)⁻¹ +
            ∑ k ∈ Finset.Icc 1 (p - 1), ((p - k : ℕ) : ℚ)⁻¹ := by
          rw [← hflip, ← harmonic_eq_sum_Icc]
      _ = ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ℚ)⁻¹ + ((p - k : ℕ) : ℚ)⁻¹) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ k ∈ Finset.Icc 1 (p - 1),
            (p : ℚ) * ((1 : ℚ) / ((k : ℚ) * ((p - k : ℕ) : ℚ))) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpk0 : ((p - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsub : ((p - k : ℕ) : ℚ) = (p : ℚ) - (k : ℚ) := by
            rw [Nat.cast_sub (by omega)]
          field_simp [hk0, hpk0]
          rw [hsub]
          ring
      _ = (p : ℚ) * ∑ k ∈ Finset.Icc 1 (p - 1),
            (1 : ℚ) / ((k : ℚ) * ((p - k : ℕ) : ℚ)) := by
          rw [Finset.mul_sum]
  have hc' : ∑ k ∈ Finset.Icc 1 (p - 1), ((m k : ℤ) : ℚ) = (p : ℚ) * (c : ℚ) := by
    rw [← Int.cast_sum, hc]
    push_cast
    rfl
  rw [hsum_inv_prod, hc'] at htwice
  refine ⟨c, 2 * (D : ℤ), ?_, ?_⟩
  · intro hd
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hd with h2 | hD
    · have hle : p ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) h2)
      omega
    · exact hp_not_dvd_D (Int.ofNat_dvd.mp hD)
  · push_cast
    rw [show harmonic (p - 1) = (2 * harmonic (p - 1)) / 2 by ring, htwice]
    ring

private lemma block_hasDivNum {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (a : ℕ) :
    HasDivNum p (∑ r ∈ Finset.Icc 1 (p - 1), ((a * p + r : ℕ) : ℚ)⁻¹) := by
  let B : ℚ := ∑ r ∈ Finset.Icc 1 (p - 1), ((a * p + r : ℕ) : ℚ)⁻¹
  have hflip : B = ∑ r ∈ Finset.Icc 1 (p - 1), ((a * p + (p - r) : ℕ) : ℚ)⁻¹ := by
    dsimp only [B]
    symm
    refine Finset.sum_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Icc] at hr ⊢
      omega
    · intro r₁ hr₁ r₂ hr₂ h
      rw [Finset.mem_Icc] at hr₁ hr₂
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      exact ⟨p - r, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro r _
      rfl
  have h2B : 2 * B = ∑ r ∈ Finset.Icc 1 (p - 1),
      (((a * p + r : ℕ) : ℚ)⁻¹ + ((a * p + (p - r) : ℕ) : ℚ)⁻¹) := by
    calc 2 * B = B + B := by ring
      _ = ∑ r ∈ Finset.Icc 1 (p - 1), ((a * p + r : ℕ) : ℚ)⁻¹ +
            ∑ r ∈ Finset.Icc 1 (p - 1), ((a * p + (p - r) : ℕ) : ℚ)⁻¹ := by
          conv_lhs => rhs; rw [hflip]
      _ = _ := by rw [← Finset.sum_add_distrib]
  have hsum_div : HasDivNum p (2 * B) := by
    rw [h2B]
    refine hasDivNum_sum hp _ _ fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    have hr_not : ¬ p ∣ a * p + r := by
      intro h
      have hpr : p ∣ r := (Nat.dvd_add_right (dvd_mul_left p a)).mp h
      have hle : p ≤ r := Nat.le_of_dvd hr.1 hpr
      omega
    have hpr_not : ¬ p ∣ a * p + (p - r) := by
      intro h
      have hpr : p ∣ p - r := (Nat.dvd_add_right (dvd_mul_left p a)).mp h
      have hle : p ≤ p - r := Nat.le_of_dvd (by omega) hpr
      omega
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    refine ⟨2 * (a : ℤ) + 1, ((a * p + r : ℕ) : ℤ) * ((a * p + (p - r) : ℕ) : ℤ), ?_, ?_⟩
    · intro hd
      rcases hp_int.dvd_or_dvd hd with h1 | h2
      · exact hr_not (Int.ofNat_dvd.mp h1)
      · exact hpr_not (Int.ofNat_dvd.mp h2)
    · have h10 : ((a * p + r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h20 : ((a * p + (p - r) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : ((p - r : ℕ) : ℚ) = (p : ℚ) - (r : ℚ) := by
        rw [Nat.cast_sub (by omega)]
      push_cast at h10 h20 ⊢
      rw [hsub] at h20 ⊢
      field_simp [h10, h20] <;> ring
  rcases hsum_div with ⟨c, d, hd, h2eq⟩
  refine ⟨c, 2 * d, ?_, ?_⟩
  · intro h
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd h with h2 | hd'
    · have hle : p ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) h2)
      omega
    · exact hd hd'
  · have hBeq : (∑ r ∈ Finset.Icc 1 (p - 1), ((a * p + r : ℕ) : ℚ)⁻¹) = (2 * B) / 2 := by
      dsimp only [B]
      ring
    rw [hBeq, h2eq]
    push_cast
    ring

private lemma harmonic_p_sq_sub_p_eq {p : ℕ} (hp : p.Prime) :
    harmonic (p ^ 2 - p) =
      harmonic (p - 1) / (p : ℚ) +
        ∑ a ∈ Finset.range (p - 1), ∑ r ∈ Finset.Icc 1 (p - 1), ((a * p + r : ℕ) : ℚ)⁻¹ := by
  have hp1 : 1 ≤ p := hp.pos
  have hmul_sub : (p - 1) * p = p ^ 2 - p := by
    rw [Nat.sub_mul, one_mul, sq]
  rw [harmonic_eq_sum_Icc]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p ^ 2 - p)) (fun n => p ∣ n)]
  have hmult : ∑ n ∈ (Finset.Icc 1 (p ^ 2 - p)).filter (fun n => p ∣ n), (n : ℚ)⁻¹ =
      harmonic (p - 1) / (p : ℚ) := by
    rw [harmonic_eq_sum_Icc, Finset.sum_div]
    symm
    refine Finset.sum_bij (fun k _ => k * p) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_left p k⟩
      · exact Nat.mul_pos hk.1 hp1
      · rw [← hmul_sub]
        exact Nat.mul_le_mul_right p hk.2
    · intro a _ b _ hab
      exact Nat.mul_right_cancel hp.pos hab
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn.2 with ⟨k, rfl⟩
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, mul_comm k p⟩
      · by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        simp at hn
      · rw [← hmul_sub, mul_comm p k] at hn
        exact Nat.le_of_mul_le_mul_right hn.1.2 hp.pos
    · intro k _
      push_cast
      rw [mul_inv, div_eq_mul_inv] <;> ring
  have hnonmult : ∑ n ∈ (Finset.Icc 1 (p ^ 2 - p)).filter (fun n => ¬ p ∣ n), (n : ℚ)⁻¹ =
      ∑ a ∈ Finset.range (p - 1), ∑ r ∈ Finset.Icc 1 (p - 1), ((a * p + r : ℕ) : ℚ)⁻¹ := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun ar _ => ar.1 * p + ar.2) ?_ ?_ ?_ ?_
    · rintro ⟨a, r⟩ har
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at har
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have ha1 : a + 1 ≤ p - 1 := har.1
        have hle1 : a * p + r ≤ a * p + (p - 1) := Nat.add_le_add_left har.2.2 _
        have hle2 : a * p + (p - 1) ≤ (a + 1) * p := by
          rw [add_mul, one_mul]
          omega
        have hle3 : (a + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p ha1
        rw [← hmul_sub]
        exact le_trans hle1 (le_trans hle2 hle3)
      · intro hdvd
        have hpr : p ∣ r := (Nat.dvd_add_right (dvd_mul_left p a)).mp hdvd
        have hle : p ≤ r := Nat.le_of_dvd har.2.1 hpr
        omega
    · rintro ⟨a₁, r₁⟩ h₁ ⟨a₂, r₂⟩ h₂ heq
      dsimp only at heq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at h₁ h₂
      have ha : a₁ = a₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hmul : (a₁ + 1) * p ≤ a₂ * p := Nat.mul_le_mul_right p hlt
          rw [add_mul, one_mul] at hmul
          omega
        · have hmul : (a₂ + 1) * p ≤ a₁ * p := Nat.mul_le_mul_right p hlt
          rw [add_mul, one_mul] at hmul
          omega
      subst ha
      have hr : r₁ = r₂ := by omega
      subst hr
      rfl
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hmod_ne : n % p ≠ 0 := fun h0 => hn.2 (Nat.dvd_of_mod_eq_zero h0)
      have hmod_lt : n % p < p := Nat.mod_lt n hp.pos
      have hdiv_lt : n / p < p - 1 := by
        by_contra hge
        have hle : p - 1 ≤ n / p := Nat.le_of_not_lt hge
        have hmul1 : (p - 1) * p ≤ n / p * p := Nat.mul_le_mul_right p hle
        have hmul2 : n / p * p ≤ n := by have := Nat.div_add_mod' n p; omega
        have hle_n : n ≤ (p - 1) * p := hmul_sub.symm ▸ hn.1.2
        have heq_n : n = (p - 1) * p := by omega
        apply hn.2
        rw [heq_n]
        exact dvd_mul_left p (p - 1)
      refine ⟨(n / p, n % p), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hdiv_lt,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      exact Nat.div_add_mod' n p
    · intro ar _
      rfl
  rw [hmult, hnonmult]

private lemma harmonic_p_sq_sub_one_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    harmonic (p ^ 2 - 1) =
      harmonic (p ^ 2 - p) +
        ∑ r ∈ Finset.Icc 1 (p - 1), (((p - 1) * p + r : ℕ) : ℚ)⁻¹ := by
  have hmul_sub : (p - 1) * p = p ^ 2 - p := by
    rw [Nat.sub_mul, one_mul, sq]
  have hp_sq_ge : p ≤ p ^ 2 := by nlinarith
  have h1_sq_le : 1 ≤ p ^ 2 := by nlinarith
  have hdiff : (p ^ 2 - p) + (p - 1) = p ^ 2 - 1 := by
    zify [hp_sq_ge, h1_sq_le, show 1 ≤ p from by omega]
    ring
  have hp2 : p ^ 2 - p + 1 ≤ p ^ 2 - 1 := by omega
  have h1le : 1 ≤ p ^ 2 - p := by
    rw [← hmul_sub]
    exact Nat.mul_pos (by omega) (by omega)
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
  have hunion : Finset.Icc 1 (p ^ 2 - 1) =
      Finset.Icc 1 (p ^ 2 - p) ∪ Finset.Icc (p ^ 2 - p + 1) (p ^ 2 - 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (p ^ 2 - p)) (Finset.Icc (p ^ 2 - p + 1) (p ^ 2 - 1)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  symm
  refine Finset.sum_bij (fun r _ => (p - 1) * p + r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_Icc] at hr ⊢
    rw [hmul_sub]
    omega
  · intro r₁ _ r₂ _ h
    exact add_left_cancel h
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨k - (p ^ 2 - p), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [hmul_sub]
    omega
  · intro r _
    rfl

theorem solution : type_of% @EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset := by
  intro p hp hp5
  obtain ⟨c, d, hd, hwol⟩ := wolstenholme_rat hp hp5
  have hdiv_p_sub_1 : HasDivNum p (harmonic (p - 1)) :=
    ⟨(p : ℤ) * c, d, hd, by rw [hwol]; push_cast; ring⟩
  have hdiv_p_sub_1_div : HasDivNum p (harmonic (p - 1) / (p : ℚ)) := by
    refine ⟨c, d, hd, ?_⟩
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h => hd (h ▸ dvd_zero _))
    rw [hwol]
    push_cast
    field_simp [hp0, hd0] <;> ring
  have hdiv_p2_sub_p : HasDivNum p (harmonic (p ^ 2 - p)) := by
    rw [harmonic_p_sq_sub_p_eq hp]
    exact hasDivNum_add hp hdiv_p_sub_1_div
      (hasDivNum_sum hp _ _ fun a _ => block_hasDivNum hp hp5 a)
  have hdiv_p2_sub_1 : HasDivNum p (harmonic (p ^ 2 - 1)) := by
    rw [harmonic_p_sq_sub_one_eq hp hp5]
    exact hasDivNum_add hp hdiv_p2_sub_p (block_hasDivNum hp hp5 (p - 1))
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  have hp_sq_ge : 25 ≤ p ^ 2 := by nlinarith
  rcases hn with rfl | rfl | rfl
  · exact ⟨by omega, hasDivNum_dvd_num hp hdiv_p_sub_1⟩
  · refine ⟨?_, hasDivNum_dvd_num hp hdiv_p2_sub_p⟩
    rw [show p ^ 2 - p = (p - 1) * p by rw [Nat.sub_mul, one_mul, sq]]
    exact Nat.mul_pos (by omega) (by omega)
  · refine ⟨?_, hasDivNum_dvd_num hp hdiv_p2_sub_1⟩
    omega

end Submission
