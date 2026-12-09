import FormalConjectures.Arxiv.«2602.05192».FirstProof4
namespace Submission

open Polynomial Finset ENNReal Arxiv.«2602.05192»
open scoped Nat

private lemma quad_eq_of_roots {p : ℝ[X]} (hp_deg : p.degree = (2 : ℕ))
    (hp_card : p.roots.card = 2) (hp_monic : p.Monic) :
    ∃ u v : ℝ, p.roots = {u, v} ∧ p = (X - C u) * (X - C v) := by
  have hp_nat : p.natDegree = 2 := natDegree_eq_of_degree_eq_some hp_deg
  obtain ⟨u, v, huv⟩ := Multiset.card_eq_two.mp hp_card
  refine ⟨u, v, huv, ?_⟩
  have hdvd : (X - C u) * (X - C v) ∣ p := by
    have h := Polynomial.prod_multiset_X_sub_C_dvd p
    rw [huv] at h
    simpa using h
  obtain ⟨k, hk⟩ := hdvd
  set d := (X - C u) * (X - C v)
  have hd_monic : d.Monic := (monic_X_sub_C u).mul (monic_X_sub_C v)
  have hd_ne : d ≠ 0 := hd_monic.ne_zero
  have hk_ne : k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    exact hp_monic.ne_zero hk
  have hd_nat : d.natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero u) (X_sub_C_ne_zero v),
        natDegree_X_sub_C, natDegree_X_sub_C]
  have hk_nat : k.natDegree = 0 := by
    have hdeg := congr_arg Polynomial.natDegree hk
    rw [natDegree_mul hd_ne hk_ne, hd_nat, hp_nat] at hdeg
    omega
  have hk_lead : k.leadingCoeff = 1 := by
    have hlc := congr_arg Polynomial.leadingCoeff hk
    rw [leadingCoeff_mul, hd_monic, hp_monic, one_mul] at hlc
    exact hlc.symm
  have hk_one : k = 1 := by
    rw [eq_C_of_natDegree_eq_zero hk_nat]
    have hcoeff0 : k.coeff 0 = 1 := by
      rw [← hk_nat]
      exact hk_lead
    rw [hcoeff0, map_one]
  rw [hk, hk_one, mul_one]

private lemma inv_phi_of_roots_pair {p : ℝ[X]} {u v : ℝ} (hroots : p.roots = {u, v}) :
    1 / Φ p = ENNReal.ofReal ((u - v) ^ 2 / 2) := by
  by_cases huv : u = v
  · subst huv
    have hnot : ¬ p.roots.Nodup := by
      rw [hroots]
      simp
    have hphi : Φ p = ⊤ := by
      unfold Φ
      exact if_neg hnot
    rw [hphi]
    simp
  · have hnodup : p.roots.Nodup := by
      rw [hroots]
      simp [huv]
    have hfin : p.roots.toFinset = {u, v} := by
      rw [hroots]
      ext x
      simp
    have hsum : ∑ i ∈ p.roots.toFinset, (∑ j ∈ p.roots.toFinset.erase i, 1 / (i - j)) ^ 2 =
        2 / (u - v) ^ 2 := by
      rw [hfin, Finset.sum_pair huv]
      have her1 : ({u, v} : Finset ℝ).erase u = {v} := by
        rw [Finset.erase_insert (by simp [huv])]
      have her2 : ({u, v} : Finset ℝ).erase v = {u} := by
        rw [Finset.pair_comm, Finset.erase_insert (by simp [Ne.symm huv])]
      rw [her1, her2, Finset.sum_singleton, Finset.sum_singleton]
      have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
      have hne' : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
      field_simp
      ring
    have hphi : Φ p = ENNReal.ofReal (2 / (u - v) ^ 2) := by
      unfold Φ
      rw [if_pos hnodup]
      dsimp only
      rw [hsum]
      rfl
    rw [hphi, one_div]
    have hpos : 0 < 2 / (u - v) ^ 2 := by
      have : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv)
      positivity
    rw [← ENNReal.ofReal_inv_of_pos hpos]
    congr 1
    rw [inv_div]

private lemma quad_coeff_0 (u v : ℝ) : ((X - C u) * (X - C v)).coeff 0 = u * v := by
  have h : (X - C u) * (X - C v) = X ^ 2 + C (-(u + v)) * X + C (u * v) := by
    simp only [map_neg, map_add, map_mul]; ring
  rw [h]
  simp

private lemma quad_coeff_1 (u v : ℝ) : ((X - C u) * (X - C v)).coeff 1 = -(u + v) := by
  have h : (X - C u) * (X - C v) = X ^ 2 + C (-(u + v)) * X + C (u * v) := by
    simp only [map_neg, map_add, map_mul]; ring
  rw [h]
  simp

private lemma quad_coeff_2 (u v : ℝ) : ((X - C u) * (X - C v)).coeff 2 = 1 := by
  have h : (X - C u) * (X - C v) = X ^ 2 + C (-(u + v)) * X + C (u * v) := by
    simp only [map_neg, map_add, map_mul]; ring
  rw [h]
  simp

private lemma conv2_eq (u v w z : ℝ) :
    finiteAdditiveConvolution 2 ((X - C u) * (X - C v)) ((X - C w) * (X - C z)) =
      X ^ 2 + C (-(u + v) + -(w + z)) * X +
        C (u * v + (1 / 2 : ℝ) * (-(u + v)) * (-(w + z)) + w * z) := by
  set p := (X - C u) * (X - C v)
  set q := (X - C w) * (X - C z)
  have hp0 : p.coeff 0 = u * v := quad_coeff_0 u v
  have hp1 : p.coeff 1 = -(u + v) := quad_coeff_1 u v
  have hp2 : p.coeff 2 = 1 := quad_coeff_2 u v
  have hq0 : q.coeff 0 = w * z := quad_coeff_0 w z
  have hq1 : q.coeff 1 = -(w + z) := quad_coeff_1 w z
  have hq2 : q.coeff 2 = 1 := quad_coeff_2 w z
  have hc0 : (∑ ij ∈ antidiagonal 0,
      ((2 - ij.1)! * (2 - ij.2)! : ℝ) / (2 ! * (2 - 0)! : ℝ) *
        p.coeff (2 - ij.1) * q.coeff (2 - ij.2)) = 1 := by
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    norm_num [Nat.factorial, hp2, hq2]
  have hc1 : (∑ ij ∈ antidiagonal 1,
      ((2 - ij.1)! * (2 - ij.2)! : ℝ) / (2 ! * (2 - 1)! : ℝ) *
        p.coeff (2 - ij.1) * q.coeff (2 - ij.2)) = -(u + v) + -(w + z) := by
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    norm_num [Nat.factorial, hp1, hp2, hq1, hq2]
    ring
  have hc2 : (∑ ij ∈ antidiagonal 2,
      ((2 - ij.1)! * (2 - ij.2)! : ℝ) / (2 ! * (2 - 2)! : ℝ) *
        p.coeff (2 - ij.1) * q.coeff (2 - ij.2)) =
        u * v + (1 / 2 : ℝ) * (-(u + v)) * (-(w + z)) + w * z := by
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    norm_num [Nat.factorial, hp0, hp1, hp2, hq0, hq1, hq2]
    ring
  unfold finiteAdditiveConvolution
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  dsimp only
  rw [hc0, hc1, hc2]
  simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, pow_zero, pow_one,
    one_smul, smul_eq_C_mul, mul_one]

theorem solution : type_of% @Arxiv.«2602.05192».four_2 := by
  intro p q hp_deg hp_card hq_deg hq_card hp_monic hq_monic
  obtain ⟨u, v, hp_roots, hp_eq⟩ := quad_eq_of_roots hp_deg hp_card hp_monic
  obtain ⟨w, z, hq_roots, hq_eq⟩ := quad_eq_of_roots hq_deg hq_card hq_monic
  change 1 / Φ p + 1 / Φ q ≤ 1 / Φ (finiteAdditiveConvolution 2 p q)
  rw [inv_phi_of_roots_pair hp_roots, inv_phi_of_roots_pair hq_roots]
  set D : ℝ := (u - v) ^ 2 + (w - z) ^ 2
  have hD : 0 ≤ D := by positivity
  set m : ℝ := (u + v + w + z) / 2
  set δ : ℝ := Real.sqrt D / 2
  set r₁ : ℝ := m + δ
  set r₂ : ℝ := m - δ
  have hsq : Real.sqrt D ^ 2 = (u - v) ^ 2 + (w - z) ^ 2 := Real.sq_sqrt hD
  have hconv : finiteAdditiveConvolution 2 p q = (X - C r₁) * (X - C r₂) := by
    rw [hp_eq, hq_eq, conv2_eq]
    have h1 : -(r₁ + r₂) = -(u + v) + -(w + z) := by dsimp [r₁, r₂, m]; ring
    have h2 : r₁ * r₂ = u * v + (1 / 2 : ℝ) * (-(u + v)) * (-(w + z)) + w * z := by
      dsimp [r₁, r₂, m, δ]
      linear_combination (-1 / 4 : ℝ) * hsq
    rw [show (X - C r₁) * (X - C r₂) = X ^ 2 + C (-(r₁ + r₂)) * X + C (r₁ * r₂) from by
      simp only [map_neg, map_add, map_mul]; ring]
    rw [h1, h2]
  have hroots_conv : (finiteAdditiveConvolution 2 p q).roots = {r₁, r₂} := by
    rw [hconv, roots_mul (mul_ne_zero (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂)),
        roots_X_sub_C, roots_X_sub_C]
    simp only [Multiset.singleton_add, Multiset.insert_eq_cons]
  rw [inv_phi_of_roots_pair hroots_conv]
  have hdiff : (r₁ - r₂) ^ 2 = (u - v) ^ 2 + (w - z) ^ 2 := by
    dsimp [r₁, r₂, δ]
    linear_combination hsq
  rw [hdiff, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]

end Submission
