import FormalConjectures.ErdosProblems.«270»
namespace Submission
open Filter

def P : ℕ → ℕ
  | 0 => 2
  | n + 1 => 2 * (2 * n + 3) * P n

lemma P_pos (n : ℕ) : 0 < P n := by
  induction n with
  | zero => simp [P]
  | succ n ih => simp only [P]; positivity

lemma prod_eq (n : ℕ) :
    ∏ i ∈ Finset.Icc (n + 2) (n + 1 + id (n + 1)), (i : ℝ) = (P n : ℝ) := by
  induction n with
  | zero => norm_num [P]
  | succ n ih =>
    simp only [id] at ih ⊢
    have h1 : ∏ i ∈ Finset.Icc (n + 2) (2 * n + 4), (i : ℝ)
        = (n + 2 : ℝ) * ∏ i ∈ Finset.Icc (n + 3) (2 * n + 4), (i : ℝ) := by
      rw [← Finset.insert_Icc_add_one_left_eq_Icc (show n + 2 ≤ 2 * n + 4 by omega),
        Finset.prod_insert (by simp), show n + 2 + 1 = n + 3 by ring]
      push_cast; ring
    have h2 : ∏ i ∈ Finset.Icc (n + 2) (2 * n + 4), (i : ℝ)
        = (∏ i ∈ Finset.Icc (n + 2) (2 * n + 2), (i : ℝ)) * (2 * n + 3) * (2 * n + 4) := by
      rw [show 2 * n + 4 = (2 * n + 3) + 1 by ring, Finset.prod_Icc_succ_top (by omega),
        show 2 * n + 3 = (2 * n + 2) + 1 by ring, Finset.prod_Icc_succ_top (by omega)]
      push_cast; ring
    have e1 : n + 1 + 1 + (n + 1 + 1) = 2 * n + 4 := by ring
    have e2 : n + 1 + (n + 1) = 2 * n + 2 := by ring
    rw [e2] at ih
    rw [show n + 1 + 2 = n + 3 by ring, e1]
    have hpos : (0 : ℝ) < n + 2 := by positivity
    have := h1.symm.trans h2
    rw [ih] at this
    simp only [P]; push_cast
    have key : (n + 2 : ℝ) * ∏ i ∈ Finset.Icc (n + 3) (2 * n + 4), (i : ℝ)
        = (n + 2 : ℝ) * (2 * (2 * n + 3) * P n) := by rw [this]; ring
    exact mul_left_cancel₀ hpos.ne.symm key

lemma P_dvd {n N : ℕ} (h : n ≤ N) : P n ∣ P N := by
  induction N with
  | zero => simp at h; subst h; rfl
  | succ N ih =>
    rcases Nat.lt_or_ge n (N + 1) with h1 | h1
    · exact (ih (by omega)).trans (Dvd.intro_left _ rfl)
    · rw [show n = N + 1 by omega]

lemma P_ge (N k : ℕ) : P N * (4 * N + 6) ^ k ≤ P (N + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← add_assoc, P]
    calc P N * ((4 * N + 6) ^ k * (4 * N + 6)) = (P N * (4 * N + 6) ^ k) * (4 * N + 6) := by ring
      _ ≤ P (N + k) * (2 * (2 * (N + k) + 3)) := Nat.mul_le_mul ih (by omega)
      _ = 2 * (2 * (N + k) + 3) * P (N + k) := by ring

lemma P_ge_two_pow (n : ℕ) : 2 ^ n ≤ P n := by
  have := P_ge 0 n
  simp [P] at this
  calc 2 ^ n ≤ 6 ^ n := Nat.pow_le_pow_left (by norm_num) n
    _ ≤ P n := by linarith

lemma summable_t : Summable (fun n : ℕ => ((P n : ℝ))⁻¹) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num))
  intro n
  rw [one_div_pow, ← inv_eq_one_div]
  apply inv_anti₀ (by positivity)
  exact_mod_cast P_ge_two_pow n

theorem solution : type_of% @Erdos270.erdos_270.variants.linear := by
  unfold Erdos270.series
  simp only [prod_eq]
  set S := tsum (fun n : ℕ => ((P n : ℝ))⁻¹) with hS
  rintro ⟨r, hr⟩
  set N := r.den
  set D := P N
  have hD : (0 : ℝ) < D := by exact_mod_cast P_pos N
  have hsplit := (summable_t.sum_add_tsum_nat_add (N + 1)).symm
  rw [← hS] at hsplit
  -- integer part
  have hK : (D : ℝ) * ∑ i ∈ Finset.range (N + 1), ((P i : ℝ))⁻¹
      = ((∑ i ∈ Finset.range (N + 1), D / P i : ℕ) : ℝ) := by
    rw [Finset.mul_sum]; push_cast
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_div (P_dvd (by simp at hi; omega)) (by exact_mod_cast (P_pos i).ne.symm)]
    ring
  generalize hKg : (∑ i ∈ Finset.range (N + 1), D / P i : ℕ) = K at hK
  set T := tsum (fun k : ℕ => ((P (k + (N + 1)) : ℝ))⁻¹)
  set c : ℝ := 1 / (4 * N + 6)
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by
    rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hsT : Summable (fun k : ℕ => ((P (k + (N + 1)) : ℝ))⁻¹) :=
    (summable_nat_add_iff (N + 1)).mpr summable_t
  have hb : ∀ k : ℕ, (D : ℝ) * ((P (k + (N + 1)) : ℝ))⁻¹ ≤ c * c ^ k := by
    intro k
    have h := P_ge N (k + 1)
    rw [show N + (k + 1) = k + (N + 1) by ring] at h
    have hh : (D : ℝ) * (4 * N + 6) ^ (k + 1) ≤ P (k + (N + 1)) := by exact_mod_cast h
    have hp : (0:ℝ) < P (k + (N + 1)) := by exact_mod_cast P_pos _
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    have hq : c * (4 * N + 6) = 1 := by simp only [c]; field_simp
    calc (D : ℝ) = D * (c * (4 * N + 6)) ^ (k + 1) := by rw [hq, one_pow, mul_one]
      _ = c * c ^ k * (D * (4 * N + 6) ^ (k + 1)) := by rw [mul_pow, pow_succ]; ring
      _ ≤ c * c ^ k * P (k + (N + 1)) := by gcongr
  have hT0 : 0 < (D : ℝ) * T := by
    apply mul_pos hD
    exact hsT.tsum_pos (fun k => by positivity) 0 (inv_pos.mpr (by exact_mod_cast P_pos _))
  have hT1 : (D : ℝ) * T ≤ c / (1 - c) := by
    rw [← tsum_mul_left]
    calc tsum (fun k : ℕ => (D : ℝ) * ((P (k + (N + 1)) : ℝ))⁻¹) ≤ tsum (fun k : ℕ => c * c ^ k) :=
          (hsT.mul_left _).tsum_le_tsum hb ((summable_geometric_of_lt_one hc0.le hc1).mul_left _)
      _ = c / (1 - c) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hc0.le hc1]; ring
  have hcc : c / (1 - c) = 1 / (4 * N + 5) := by
    have h5 : (4 * (N : ℝ) + 5) ≠ 0 := by positivity
    have h6 : (4 * (N : ℝ) + 6) ≠ 0 := by positivity
    have h1c : 1 - c = (4 * N + 5) / (4 * N + 6) := by
      simp only [c]; field_simp; ring
    rw [h1c, div_div_eq_mul_div]
    simp only [c]
    rw [div_mul_cancel₀ _ h6]
  have hden : (0 : ℝ) < N := by exact_mod_cast r.den_pos
  have hsmall : (N : ℝ) * (D * T) < 1 := by
    rw [hcc] at hT1
    calc (N : ℝ) * (D * T) ≤ N * (1 / (4 * N + 5)) := by gcongr
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have hpos : 0 < (N : ℝ) * (D * T) := by positivity
  -- integrality
  have hr2 : (N : ℝ) * S = r.num := by
    rw [← hr]; exact_mod_cast Rat.den_mul_eq_num r
  have hint : (N : ℝ) * (D * T) = ((r.num * D - N * (K : ℕ) : ℤ) : ℝ) := by
    push_cast
    rw [← hr2, ← hK, hsplit]; ring
  rw [hint] at hsmall hpos
  have a1 : (0 : ℤ) < r.num * D - N * (K : ℕ) := by exact_mod_cast hpos
  have a2 : r.num * D - N * (K : ℕ) < (1 : ℤ) := by exact_mod_cast hsmall
  omega

end Submission
