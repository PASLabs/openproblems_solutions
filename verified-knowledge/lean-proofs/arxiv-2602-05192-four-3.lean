import FormalConjectures.Arxiv.«2602.05192».FirstProof4

namespace Submission

open Polynomial Finset ENNReal
open scoped Nat

lemma multiset_card_three {α : Type*} [DecidableEq α] (m : Multiset α) (hm : m.card = 3) :
    ∃ r₁ r₂ r₃ : α, m = {r₁, r₂, r₃} := by
  have hne0 : m ≠ 0 := by
    intro h
    rw [h, Multiset.card_zero] at hm
    omega
  obtain ⟨r₁, hr₁⟩ := Multiset.exists_mem_of_ne_zero hne0
  set m₁ := m.erase r₁
  have hm₁ : m₁.card = 2 := by
    rw [Multiset.card_erase_of_mem hr₁, hm]
    rfl
  have hne1 : m₁ ≠ 0 := by
    intro h
    rw [h, Multiset.card_zero] at hm₁
    omega
  obtain ⟨r₂, hr₂⟩ := Multiset.exists_mem_of_ne_zero hne1
  set m₂ := m₁.erase r₂
  have hm₂ : m₂.card = 1 := by
    rw [Multiset.card_erase_of_mem hr₂, hm₁]
    rfl
  obtain ⟨r₃, hr₃⟩ := Multiset.card_eq_one.mp hm₂
  refine ⟨r₁, r₂, r₃, ?_⟩
  rw [← Multiset.cons_erase hr₁]
  change r₁ ::ₘ m₁ = _
  rw [← Multiset.cons_erase hr₂]
  change r₁ ::ₘ r₂ ::ₘ m₂ = _
  rw [hr₃]
  rfl

noncomputable def centeredCubic (μ x u : ℝ) : ℝ[X] :=
  (X - C μ) ^ 3 - C x * (X - C μ) + C u

lemma centeredCubic_expanded (μ x u : ℝ) :
    centeredCubic μ x u =
      X ^ 3 + C (-3 * μ) * X ^ 2 + C (3 * μ ^ 2 - x) * X + C (-μ ^ 3 + x * μ + u) := by
  have hC3 : C (3 : ℝ) = (3 : ℝ[X]) := by rw [← Nat.cast_ofNat, map_natCast, Nat.cast_ofNat]
  simp only [centeredCubic, map_neg, map_add, map_sub, map_mul, map_pow, hC3]
  ring

lemma centeredCubic_coeff_3 (μ x u : ℝ) : (centeredCubic μ x u).coeff 3 = 1 := by
  rw [centeredCubic_expanded]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

lemma centeredCubic_coeff_2 (μ x u : ℝ) : (centeredCubic μ x u).coeff 2 = -3 * μ := by
  rw [centeredCubic_expanded]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

lemma centeredCubic_coeff_1 (μ x u : ℝ) : (centeredCubic μ x u).coeff 1 = 3 * μ ^ 2 - x := by
  rw [centeredCubic_expanded]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

lemma centeredCubic_coeff_0 (μ x u : ℝ) :
    (centeredCubic μ x u).coeff 0 = -μ ^ 3 + x * μ + u := by
  rw [centeredCubic_expanded]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

lemma centeredCubic_coeff_ge_4 (μ x u : ℝ) {n : ℕ} (hn : 4 ≤ n) :
    (centeredCubic μ x u).coeff n = 0 := by
  rw [centeredCubic_expanded]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have h3 : n ≠ 3 := by omega
  have h2 : n ≠ 2 := by omega
  have h1 : 1 ≠ n := by omega
  have h1' : n ≠ 1 := by omega
  have h0 : n ≠ 0 := by omega
  have h0' : 0 ≠ n := by omega
  simp [h3, h2, h1, h1', h0, h0']

lemma convolution_3_centered (p q : ℝ[X]) (μp xp up μq xq uq : ℝ)
    (hp : p = centeredCubic μp xp up) (hq : q = centeredCubic μq xq uq) :
    Arxiv.«2602.05192».finiteAdditiveConvolution 3 p q =
      centeredCubic (μp + μq) (xp + xq) (up + uq) := by
  have hr_nat : (Arxiv.«2602.05192».finiteAdditiveConvolution 3 p q).natDegree ≤ 3 := by
    simp only [Arxiv.«2602.05192».finiteAdditiveConvolution]
    apply (natDegree_sum_le _ _).trans
    apply Finset.sup_le
    intro k _
    apply (natDegree_smul_le _ _).trans
    exact (natDegree_X_pow_le (3 - k)).trans (Nat.sub_le 3 k)
  ext n
  rcases lt_or_ge n 4 with hn | hn
  · have hp0 : p.coeff 0 = -μp ^ 3 + xp * μp + up := by rw [hp]; exact centeredCubic_coeff_0 μp xp up
    have hp1 : p.coeff 1 = 3 * μp ^ 2 - xp := by rw [hp]; exact centeredCubic_coeff_1 μp xp up
    have hp2 : p.coeff 2 = -3 * μp := by rw [hp]; exact centeredCubic_coeff_2 μp xp up
    have hp3 : p.coeff 3 = 1 := by rw [hp]; exact centeredCubic_coeff_3 μp xp up
    have hq0 : q.coeff 0 = -μq ^ 3 + xq * μq + uq := by rw [hq]; exact centeredCubic_coeff_0 μq xq uq
    have hq1 : q.coeff 1 = 3 * μq ^ 2 - xq := by rw [hq]; exact centeredCubic_coeff_1 μq xq uq
    have hq2 : q.coeff 2 = -3 * μq := by rw [hq]; exact centeredCubic_coeff_2 μq xq uq
    have hq3 : q.coeff 3 = 1 := by rw [hq]; exact centeredCubic_coeff_3 μq xq uq
    have ha0 : antidiagonal 0 = {(0, 0)} := by decide
    have ha1 : antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    have ha2 : antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    have ha3 : antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
    simp only [Arxiv.«2602.05192».finiteAdditiveConvolution, finsetSum_coeff, coeff_smul,
      smul_eq_mul, coeff_X_pow]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    interval_cases n
    · rw [centeredCubic_coeff_0]
      simp [ha3, hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3, Nat.factorial]
      norm_num; ring
    · rw [centeredCubic_coeff_1]
      simp [ha2, hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3, Nat.factorial]
      norm_num; ring
    · rw [centeredCubic_coeff_2]
      simp [ha1, hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3, Nat.factorial]
      norm_num; ring
    · rw [centeredCubic_coeff_3]
      simp [ha0, hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3, Nat.factorial]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr_nat hn),
      centeredCubic_coeff_ge_4 _ _ _ hn]

open scoped Classical

lemma phi_sum_identity (u₁ u₂ u₃ x u : ℝ)
    (hsum : u₁ + u₂ + u₃ = 0)
    (hx : x = -(u₁ * u₂ + u₂ * u₃ + u₃ * u₁))
    (hu : u = -(u₁ * u₂ * u₃))
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    (1 / (u₁ - u₂) + 1 / (u₁ - u₃)) ^ 2 +
    (1 / (u₂ - u₁) + 1 / (u₂ - u₃)) ^ 2 +
    (1 / (u₃ - u₁) + 1 / (u₃ - u₂)) ^ 2 =
      18 * x ^ 2 / (4 * x ^ 3 - 27 * u ^ 2) := by
  have hu3 : u₃ = -(u₁ + u₂) := by linarith
  subst hu3
  have hx_poly : x = u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 := by rw [hx]; ring
  have hu_poly : u = u₁ * u₂ * (u₁ + u₂) := by rw [hu]; ring
  rw [hx_poly, hu_poly]
  have d12 : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr h12
  have d13 : u₁ - -(u₁ + u₂) ≠ 0 := sub_ne_zero.mpr h13
  have d21 : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have d23 : u₂ - -(u₁ + u₂) ≠ 0 := sub_ne_zero.mpr h23
  have d31 : -(u₁ + u₂) - u₁ ≠ 0 := sub_ne_zero.mpr h13.symm
  have d32 : -(u₁ + u₂) - u₂ ≠ 0 := sub_ne_zero.mpr h23.symm
  have hdisc : 4 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) ^ 3 - 27 * (u₁ * u₂ * (u₁ + u₂)) ^ 2 ≠ 0 := by
    have heq : 4 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) ^ 3 - 27 * (u₁ * u₂ * (u₁ + u₂)) ^ 2 =
        (u₁ - u₂) ^ 2 * (u₂ - -(u₁ + u₂)) ^ 2 * (-(u₁ + u₂) - u₁) ^ 2 := by ring
    rw [heq]
    positivity
  rw [eq_div_iff hdisc]
  field_simp
  ring

lemma phi_of_nodup_roots (p : ℝ[X]) (r₁ r₂ r₃ : ℝ)
    (hroots : p.roots = {r₁, r₂, r₃}) (hnodup : p.roots.Nodup) :
    let μ := (r₁ + r₂ + r₃) / 3
    let u₁ := r₁ - μ
    let u₂ := r₂ - μ
    let u₃ := r₃ - μ
    let x := -(u₁ * u₂ + u₂ * u₃ + u₃ * u₁)
    let u := -(u₁ * u₂ * u₃)
    0 < x ∧ 0 < 4 * x ^ 3 - 27 * u ^ 2 ∧
    Arxiv.«2602.05192».Φ p = ENNReal.ofReal (18 * x ^ 2 / (4 * x ^ 3 - 27 * u ^ 2)) := by
  intro μ u₁ u₂ u₃ x u
  have hnd : ({r₁, r₂, r₃} : Multiset ℝ).Nodup := hroots ▸ hnodup
  simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
    Multiset.mem_singleton, Multiset.nodup_singleton, not_or, and_true] at hnd
  have hr12 : r₁ ≠ r₂ := hnd.1.1
  have hr13 : r₁ ≠ r₃ := hnd.1.2
  have hr23 : r₂ ≠ r₃ := hnd.2
  have hu12 : u₁ ≠ u₂ := fun h => hr12 (by dsimp [u₁, u₂] at h; linarith)
  have hu13 : u₁ ≠ u₃ := fun h => hr13 (by dsimp [u₁, u₃] at h; linarith)
  have hu23 : u₂ ≠ u₃ := fun h => hr23 (by dsimp [u₂, u₃] at h; linarith)
  have hsum : u₁ + u₂ + u₃ = 0 := by dsimp [u₁, u₂, u₃, μ]; ring
  have hx_pos : 0 < x := by
    have hx_eq : x = ((u₁ - u₂) ^ 2 + (u₂ - u₃) ^ 2 + (u₃ - u₁) ^ 2) / 6 := by
      have hu3 : u₃ = -(u₁ + u₂) := by linarith
      dsimp [x]
      rw [hu3]
      ring
    rw [hx_eq]
    have hsq : 0 < (u₁ - u₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu12)
    have hsq2 : 0 ≤ (u₂ - u₃) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ (u₃ - u₁) ^ 2 := sq_nonneg _
    linarith
  have hdisc_pos : 0 < 4 * x ^ 3 - 27 * u ^ 2 := by
    have heq : 4 * x ^ 3 - 27 * u ^ 2 =
        (u₁ - u₂) ^ 2 * (u₂ - u₃) ^ 2 * (u₃ - u₁) ^ 2 := by
      have hu3 : u₃ = -(u₁ + u₂) := by linarith
      dsimp [x, u]
      rw [hu3]
      ring
    rw [heq]
    have d1 : 0 < (u₁ - u₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu12)
    have d2 : 0 < (u₂ - u₃) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu23)
    have d3 : 0 < (u₃ - u₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu13.symm)
    positivity
  refine ⟨hx_pos, hdisc_pos, ?_⟩
  rw [Arxiv.«2602.05192».Φ, if_pos hnodup]
  have hset : p.roots.toFinset = {r₁, r₂, r₃} := by
    ext z
    simp [hroots]
  rw [hset]
  have e1 : ({r₁, r₂, r₃} : Finset ℝ).erase r₁ = {r₂, r₃} := by
    ext z; simp only [mem_erase, mem_insert, mem_singleton]; aesop
  have e2 : ({r₁, r₂, r₃} : Finset ℝ).erase r₂ = {r₁, r₃} := by
    ext z; simp only [mem_erase, mem_insert, mem_singleton]; aesop
  have e3 : ({r₁, r₂, r₃} : Finset ℝ).erase r₃ = {r₁, r₂} := by
    ext z; simp only [mem_erase, mem_insert, mem_singleton]; aesop
  have hr1_nmem : r₁ ∉ ({r₂, r₃} : Finset ℝ) := by simp [hr12, hr13]
  have hr2_nmem : r₂ ∉ ({r₃} : Finset ℝ) := by simp [hr23]
  have hsum_val :
      ∑ i ∈ ({r₁, r₂, r₃} : Finset ℝ),
        (∑ j ∈ ({r₁, r₂, r₃} : Finset ℝ).erase i, 1 / (i - j)) ^ 2 =
      18 * x ^ 2 / (4 * x ^ 3 - 27 * u ^ 2) := by
    rw [Finset.sum_insert hr1_nmem, Finset.sum_insert hr2_nmem, Finset.sum_singleton]
    rw [e1, e2, e3]
    rw [Finset.sum_insert hr2_nmem, Finset.sum_singleton]
    rw [Finset.sum_insert (by simp [hr13] : r₁ ∉ ({r₃} : Finset ℝ)), Finset.sum_singleton]
    rw [Finset.sum_insert (by simp [hr12] : r₁ ∉ ({r₂} : Finset ℝ)), Finset.sum_singleton]
    have d12 : r₁ - r₂ = u₁ - u₂ := by dsimp [u₁, u₂]; ring
    have d13 : r₁ - r₃ = u₁ - u₃ := by dsimp [u₁, u₃]; ring
    have d21 : r₂ - r₁ = u₂ - u₁ := by dsimp [u₁, u₂]; ring
    have d23 : r₂ - r₃ = u₂ - u₃ := by dsimp [u₂, u₃]; ring
    have d31 : r₃ - r₁ = u₃ - u₁ := by dsimp [u₁, u₃]; ring
    have d32 : r₃ - r₂ = u₃ - u₂ := by dsimp [u₂, u₃]; ring
    rw [d12, d13, d21, d23, d31, d32, ← add_assoc]
    exact phi_sum_identity u₁ u₂ u₃ x u hsum rfl rfl hu12 hu13 hu23
  dsimp only
  rw [hsum_val]
  rfl

lemma cubic_factor_and_params (p : ℝ[X])
    (hp_deg : p.degree = 3) (hp_card : p.roots.card = 3) (hp_monic : p.Monic) :
    ∃ (μ x u : ℝ),
      p = centeredCubic μ x u ∧
      0 ≤ x ∧
      0 ≤ 4 * x ^ 3 - 27 * u ^ 2 ∧
      (p.roots.Nodup →
        0 < x ∧ 0 < 4 * x ^ 3 - 27 * u ^ 2 ∧
        Arxiv.«2602.05192».Φ p = ENNReal.ofReal (18 * x ^ 2 / (4 * x ^ 3 - 27 * u ^ 2))) ∧
      (¬ p.roots.Nodup → 4 * x ^ 3 - 27 * u ^ 2 = 0) := by
  obtain ⟨r₁, r₂, r₃, hroots⟩ := multiset_card_three p.roots hp_card
  have hp_nat : p.natDegree = 3 := natDegree_eq_of_degree_eq_some hp_deg
  have hp_prod : p = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp_monic (by rw [hp_nat, hp_card])
    rw [hroots] at h
    simpa [mul_assoc] using h.symm
  set μ := (r₁ + r₂ + r₃) / 3
  set u₁ := r₁ - μ
  set u₂ := r₂ - μ
  set u₃ := r₃ - μ
  set x := -(u₁ * u₂ + u₂ * u₃ + u₃ * u₁)
  set u := -(u₁ * u₂ * u₃)
  have hsum : u₁ + u₂ + u₃ = 0 := by dsimp [u₁, u₂, u₃, μ]; ring
  have hu3 : u₃ = -(u₁ + u₂) := by linarith
  have hp_eq : p = centeredCubic μ x u := by
    rw [hp_prod, centeredCubic]
    have hr1 : r₁ = μ + u₁ := by dsimp [u₁]; ring
    have hr2 : r₂ = μ + u₂ := by dsimp [u₂]; ring
    have hr3 : r₃ = μ + u₃ := by dsimp [u₃]; ring
    have hx_poly : x = u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 := by dsimp [x]; rw [hu3]; ring
    have hu_poly : u = u₁ * u₂ * (u₁ + u₂) := by dsimp [u]; rw [hu3]; ring
    rw [hr1, hr2, hr3, hx_poly, hu_poly, hu3]
    simp only [map_add, map_neg, map_mul, map_pow]
    ring
  have hx_nonneg : 0 ≤ x := by
    have hx_eq : x = ((u₁ - u₂) ^ 2 + (u₂ - u₃) ^ 2 + (u₃ - u₁) ^ 2) / 6 := by
      dsimp [x]; rw [hu3]; ring
    rw [hx_eq]
    positivity
  have hdisc_eq : 4 * x ^ 3 - 27 * u ^ 2 = (u₁ - u₂) ^ 2 * (u₂ - u₃) ^ 2 * (u₃ - u₁) ^ 2 := by
    dsimp [x, u]; rw [hu3]; ring
  have hdisc_nonneg : 0 ≤ 4 * x ^ 3 - 27 * u ^ 2 := by
    rw [hdisc_eq]
    positivity
  refine ⟨μ, x, u, hp_eq, hx_nonneg, hdisc_nonneg, ?_, ?_⟩
  · intro hnd
    exact phi_of_nodup_roots p r₁ r₂ r₃ hroots hnd
  · intro hnd
    rw [hroots] at hnd
    simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
      Multiset.mem_singleton, Multiset.nodup_singleton, not_or, and_true] at hnd
    have hcases : r₁ = r₂ ∨ r₁ = r₃ ∨ r₂ = r₃ := by
      by_contra hne
      push_neg at hne
      exact hnd ⟨⟨hne.1, hne.2.1⟩, hne.2.2⟩
    rw [hdisc_eq]
    rcases hcases with h | h | h
    · have : u₁ - u₂ = 0 := by dsimp [u₁, u₂]; linarith
      simp [this]
    · have : u₃ - u₁ = 0 := by dsimp [u₁, u₃]; linarith
      simp [this]
    · have : u₂ - u₃ = 0 := by dsimp [u₂, u₃]; linarith
      simp [this]

lemma phi_of_centered_pos_disc (μ x u : ℝ) (hx : 0 < x)
    (hdisc : 0 < 4 * x ^ 3 - 27 * u ^ 2) :
    (centeredCubic μ x u).roots.Nodup ∧
    Arxiv.«2602.05192».Φ (centeredCubic μ x u) =
      ENNReal.ofReal (18 * x ^ 2 / (4 * x ^ 3 - 27 * u ^ 2)) := by
  set r := centeredCubic μ x u
  set a := Real.sqrt (x / 3)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha_sq : a ^ 2 = x / 3 := Real.sq_sqrt (by linarith)
  have hx_eq : x = 3 * a ^ 2 := by linarith
  have hu_sq_lt : u ^ 2 < (2 * a ^ 3) ^ 2 := by
    have h1 : 4 * (3 * a ^ 2) ^ 3 - 27 * u ^ 2 > 0 := by rwa [← hx_eq]
    nlinarith
  have h2a3 : 0 < 2 * a ^ 3 := by positivity
  have hu_lt : u < 2 * a ^ 3 := by
    by_contra h
    push_neg at h
    have : (2 * a ^ 3) ^ 2 ≤ u ^ 2 := by nlinarith
    linarith
  have hu_gt : -2 * a ^ 3 < u := by
    by_contra h
    push_neg at h
    have : (2 * a ^ 3) ^ 2 ≤ (-u) ^ 2 := by nlinarith
    linarith [show (-u) ^ 2 = u ^ 2 by ring]
  let g : ℝ → ℝ := fun t => t ^ 3 - x * t + u
  have hg_cont : Continuous g :=
    ((continuous_pow 3).sub (continuous_const.mul continuous_id)).add continuous_const
  have hg1 : g (-3 * a) < 0 := by
    have : g (-3 * a) = -18 * a ^ 3 + u := by dsimp [g]; rw [hx_eq]; ring
    linarith
  have hg2 : 0 < g (-a) := by
    have : g (-a) = 2 * a ^ 3 + u := by dsimp [g]; rw [hx_eq]; ring
    linarith
  have hg3 : g a < 0 := by
    have : g a = -2 * a ^ 3 + u := by dsimp [g]; rw [hx_eq]; ring
    linarith
  have hg4 : 0 < g (3 * a) := by
    have : g (3 * a) = 18 * a ^ 3 + u := by dsimp [g]; rw [hx_eq]; ring
    linarith
  have hmem1 : (0 : ℝ) ∈ Set.image g (Set.Icc (-3 * a) (-a)) :=
    intermediate_value_Icc (by linarith) hg_cont.continuousOn ⟨le_of_lt hg1, le_of_lt hg2⟩
  obtain ⟨v₁, hv₁_mem, hv₁_zero⟩ := hmem1
  have hmem2 : (0 : ℝ) ∈ Set.image g (Set.Icc (-a) a) :=
    intermediate_value_Icc' (by linarith) hg_cont.continuousOn ⟨le_of_lt hg3, le_of_lt hg2⟩
  obtain ⟨v₂, hv₂_mem, hv₂_zero⟩ := hmem2
  have hmem3 : (0 : ℝ) ∈ Set.image g (Set.Icc a (3 * a)) :=
    intermediate_value_Icc (by linarith) hg_cont.continuousOn ⟨le_of_lt hg3, le_of_lt hg4⟩
  obtain ⟨v₃, hv₃_mem, hv₃_zero⟩ := hmem3
  have hv1_lt : v₁ < -a := lt_of_le_of_ne hv₁_mem.2 (fun h => by rw [h] at hv₁_zero; linarith)
  have hv2_gt : -a < v₂ := lt_of_le_of_ne hv₂_mem.1 (fun h => by rw [← h] at hv₂_zero; linarith)
  have hv2_lt : v₂ < a := lt_of_le_of_ne hv₂_mem.2 (fun h => by rw [h] at hv₂_zero; linarith)
  have hv3_gt : a < v₃ := lt_of_le_of_ne hv₃_mem.1 (fun h => by rw [← h] at hv₃_zero; linarith)
  set w₁ := v₁ + μ
  set w₂ := v₂ + μ
  set w₃ := v₃ + μ
  have hw12 : w₁ ≠ w₂ := by dsimp [w₁, w₂]; linarith
  have hw13 : w₁ ≠ w₃ := by dsimp [w₁, w₃]; linarith
  have hw23 : w₂ ≠ w₃ := by dsimp [w₂, w₃]; linarith
  have hr_ne : r ≠ 0 := by
    intro h0
    have := centeredCubic_coeff_3 μ x u
    rw [show centeredCubic μ x u = r from rfl, h0, coeff_zero] at this
    linarith
  have hroot1 : r.IsRoot w₁ := by
    simp only [IsRoot, r, centeredCubic, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
    have : w₁ - μ = v₁ := by dsimp [w₁]; ring
    rw [this]; exact hv₁_zero
  have hroot2 : r.IsRoot w₂ := by
    simp only [IsRoot, r, centeredCubic, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
    have : w₂ - μ = v₂ := by dsimp [w₂]; ring
    rw [this]; exact hv₂_zero
  have hroot3 : r.IsRoot w₃ := by
    simp only [IsRoot, r, centeredCubic, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
    have : w₃ - μ = v₃ := by dsimp [w₃]; ring
    rw [this]; exact hv₃_zero
  have hr_nat : r.natDegree = 3 := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      exact centeredCubic_coeff_ge_4 μ x u (by omega)
    · apply le_natDegree_of_ne_zero
      rw [show r = centeredCubic μ x u from rfl, centeredCubic_coeff_3]
      norm_num
  have hr_monic : r.Monic := by
    rw [Monic, leadingCoeff, hr_nat]
    exact centeredCubic_coeff_3 μ x u
  let M : Multiset ℝ := {w₁, w₂, w₃}
  have hM_nodup : M.Nodup := by
    simp [M, Multiset.insert_eq_cons, hw12, hw13, hw23]
  have hM_card : M.card = 3 := by simp [M]
  have hle : M ≤ r.roots := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : z ∈ M
    · have hc : M.count z = 1 := Multiset.count_eq_one_of_mem hM_nodup hz
      have hz_root : z ∈ r.roots := by
        rw [mem_roots hr_ne]
        simp only [M, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hc2 : 1 ≤ r.roots.count z := Multiset.count_pos.mpr hz_root
      omega
    · have hc : M.count z = 0 := Multiset.count_eq_zero.mpr hz
      omega
  have hcard_le : r.roots.card ≤ M.card := by
    calc r.roots.card ≤ r.natDegree := card_roots' r
      _ = 3 := hr_nat
      _ = M.card := hM_card.symm
  have hr_roots_list : r.roots = {w₁, w₂, w₃} :=
    (Multiset.eq_of_le_of_card_le hle hcard_le).symm
  have hroots_nodup : r.roots.Nodup := hr_roots_list ▸ hM_nodup
  have hr_prod : r = (X - C w₁) * (X - C w₂) * (X - C w₃) := by
    have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hr_monic
      (by rw [hr_nat, hr_roots_list]; exact hM_card)
    rw [hr_roots_list] at h
    simpa [mul_assoc] using h.symm
  have hprod_exp : (X - C w₁) * (X - C w₂) * (X - C w₃) =
      X ^ 3 + C (-(w₁ + w₂ + w₃)) * X ^ 2 +
        C (w₁ * w₂ + w₂ * w₃ + w₃ * w₁) * X + C (-(w₁ * w₂ * w₃)) := by
    simp only [map_neg, map_add, map_mul]
    ring
  have hc2 : -(w₁ + w₂ + w₃) = -3 * μ := by
    have h1 : r.coeff 2 = -3 * μ := centeredCubic_coeff_2 μ x u
    rw [hr_prod, hprod_exp] at h1
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h1
    norm_num at h1
    linarith
  have hc1 : w₁ * w₂ + w₂ * w₃ + w₃ * w₁ = 3 * μ ^ 2 - x := by
    have h1 : r.coeff 1 = 3 * μ ^ 2 - x := centeredCubic_coeff_1 μ x u
    rw [hr_prod, hprod_exp] at h1
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h1
    norm_num at h1
    linarith
  have hc0 : -(w₁ * w₂ * w₃) = -μ ^ 3 + x * μ + u := by
    have h1 : r.coeff 0 = -μ ^ 3 + x * μ + u := centeredCubic_coeff_0 μ x u
    rw [hr_prod, hprod_exp] at h1
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h1
    norm_num at h1
    linarith
  have hμ_eq : (w₁ + w₂ + w₃) / 3 = μ := by linarith
  have hv_sum : v₁ + v₂ + v₃ = 0 := by dsimp [w₁, w₂, w₃] at hc2; linarith
  have hx_v : -(v₁ * v₂ + v₂ * v₃ + v₃ * v₁) = x := by
    dsimp [w₁, w₂, w₃] at hc1
    linear_combination -hc1 + 2 * μ * hv_sum
  have hu_v : -(v₁ * v₂ * v₃) = u := by
    dsimp [w₁, w₂, w₃] at hc0
    linear_combination hc0 - μ * hx_v + μ ^ 2 * hv_sum
  have hphi := phi_of_nodup_roots r w₁ w₂ w₃ hr_roots_list hroots_nodup
  dsimp only at hphi
  rw [hμ_eq] at hphi
  have h1 : w₁ - μ = v₁ := by dsimp [w₁]; ring
  have h2 : w₂ - μ = v₂ := by dsimp [w₂]; ring
  have h3 : w₃ - μ = v₃ := by dsimp [w₃]; ring
  rw [h1, h2, h3, hx_v, hu_v] at hphi
  exact ⟨hroots_nodup, hphi.2.2⟩

lemma cs_cubic_ineq (xp xq up uq : ℝ) (hxp : 0 < xp) (hxq : 0 < xq) :
    (4 * xp ^ 3 - 27 * up ^ 2) / (18 * xp ^ 2) +
    (4 * xq ^ 3 - 27 * uq ^ 2) / (18 * xq ^ 2) ≤
      (4 * (xp + xq) ^ 3 - 27 * (up + uq) ^ 2) / (18 * (xp + xq) ^ 2) := by
  have hxr : 0 < xp + xq := by linarith
  have h1 : xp ≠ 0 := ne_of_gt hxp
  have h2 : xq ≠ 0 := ne_of_gt hxq
  have h3 : xp + xq ≠ 0 := ne_of_gt hxr
  rw [← sub_nonneg]
  have hid :
      (4 * (xp + xq) ^ 3 - 27 * (up + uq) ^ 2) / (18 * (xp + xq) ^ 2) -
      ((4 * xp ^ 3 - 27 * up ^ 2) / (18 * xp ^ 2) +
       (4 * xq ^ 3 - 27 * uq ^ 2) / (18 * xq ^ 2)) =
      3 * ((up * xq ^ 2 - uq * xp ^ 2) ^ 2 +
        2 * xp * xq * (up ^ 2 * xq ^ 2 + uq ^ 2 * xp ^ 2)) /
        (2 * xp ^ 2 * xq ^ 2 * (xp + xq) ^ 2) := by
    field_simp
    ring
  rw [hid]
  positivity

lemma four_3_ordered (p q : ℝ[X])
    (hp_deg : p.degree = 3) (hp_card : p.roots.card = 3) (hp_monic : p.Monic)
    (hq_deg : q.degree = 3) (hq_card : q.roots.card = 3) (hq_monic : q.Monic)
    (hq_nd : q.roots.Nodup) :
    1 / Arxiv.«2602.05192».Φ p + 1 / Arxiv.«2602.05192».Φ q ≤
      1 / Arxiv.«2602.05192».Φ (Arxiv.«2602.05192».finiteAdditiveConvolution 3 p q) := by
  obtain ⟨μp, xp, up, hp_eq, hxp_nn, hdp_nn, hp_phi, hp_mult⟩ :=
    cubic_factor_and_params p hp_deg hp_card hp_monic
  obtain ⟨μq, xq, uq, hq_eq, _, _, hq_phi, _⟩ :=
    cubic_factor_and_params q hq_deg hq_card hq_monic
  obtain ⟨hxq_pos, hdq_pos, hΦq⟩ := hq_phi hq_nd
  have hr_eq : Arxiv.«2602.05192».finiteAdditiveConvolution 3 p q =
      centeredCubic (μp + μq) (xp + xq) (up + uq) :=
    convolution_3_centered p q μp xp up μq xq uq hp_eq hq_eq
  have hval_q_pos : 0 < 18 * xq ^ 2 / (4 * xq ^ 3 - 27 * uq ^ 2) := by positivity
  have hinv_q : 1 / Arxiv.«2602.05192».Φ q =
      ENNReal.ofReal ((4 * xq ^ 3 - 27 * uq ^ 2) / (18 * xq ^ 2)) := by
    rw [hΦq, one_div, ← ENNReal.ofReal_inv_of_pos hval_q_pos, inv_div]
  by_cases hp_nd : p.roots.Nodup
  · obtain ⟨hxp_pos, hdp_pos, hΦp⟩ := hp_phi hp_nd
    have hval_p_pos : 0 < 18 * xp ^ 2 / (4 * xp ^ 3 - 27 * up ^ 2) := by positivity
    have hinv_p : 1 / Arxiv.«2602.05192».Φ p =
        ENNReal.ofReal ((4 * xp ^ 3 - 27 * up ^ 2) / (18 * xp ^ 2)) := by
      rw [hΦp, one_div, ← ENNReal.ofReal_inv_of_pos hval_p_pos, inv_div]
    have hcs := cs_cubic_ineq xp xq up uq hxp_pos hxq_pos
    have hvp : 0 < (4 * xp ^ 3 - 27 * up ^ 2) / (18 * xp ^ 2) := by positivity
    have hvq : 0 < (4 * xq ^ 3 - 27 * uq ^ 2) / (18 * xq ^ 2) := by positivity
    have hxr_pos : 0 < xp + xq := by linarith
    have hdr_pos : 0 < 4 * (xp + xq) ^ 3 - 27 * (up + uq) ^ 2 := by
      have hpos : 0 < (4 * (xp + xq) ^ 3 - 27 * (up + uq) ^ 2) / (18 * (xp + xq) ^ 2) := by
        linarith
      have hden : 0 < 18 * (xp + xq) ^ 2 := by positivity
      exact (div_pos_iff_of_pos_right hden).mp hpos
    obtain ⟨_, hΦr⟩ := phi_of_centered_pos_disc (μp + μq) (xp + xq) (up + uq) hxr_pos hdr_pos
    have hval_r_pos : 0 < 18 * (xp + xq) ^ 2 / (4 * (xp + xq) ^ 3 - 27 * (up + uq) ^ 2) := by
      positivity
    have hinv_r : 1 / Arxiv.«2602.05192».Φ (Arxiv.«2602.05192».finiteAdditiveConvolution 3 p q) =
        ENNReal.ofReal ((4 * (xp + xq) ^ 3 - 27 * (up + uq) ^ 2) / (18 * (xp + xq) ^ 2)) := by
      rw [hr_eq, hΦr, one_div, ← ENNReal.ofReal_inv_of_pos hval_r_pos, inv_div]
    rw [hinv_p, hinv_q, hinv_r, ← ENNReal.ofReal_add (le_of_lt hvp) (le_of_lt hvq)]
    exact ENNReal.ofReal_le_ofReal hcs
  · have hdp_zero : 4 * xp ^ 3 - 27 * up ^ 2 = 0 := hp_mult hp_nd
    have hΦp_top : Arxiv.«2602.05192».Φ p = ⊤ := by
      rw [Arxiv.«2602.05192».Φ, if_neg hp_nd]
    have hinv_p : 1 / Arxiv.«2602.05192».Φ p = 0 := by
      rw [hΦp_top, div_top]
    rw [hinv_p, zero_add, hinv_q]
    rcases eq_or_lt_of_le hxp_nn with hxp_zero | hxp_pos
    · have hup_zero : up = 0 := by
        rw [← hxp_zero] at hdp_zero
        nlinarith
      rw [hr_eq, ← hxp_zero, hup_zero, zero_add, zero_add]
      obtain ⟨_, hΦr⟩ := phi_of_centered_pos_disc (μp + μq) xq uq hxq_pos hdq_pos
      rw [hΦr, one_div, ← ENNReal.ofReal_inv_of_pos hval_q_pos, inv_div]
    · have hcs := cs_cubic_ineq xp xq up uq hxp_pos hxq_pos
      have hvp_zero : (4 * xp ^ 3 - 27 * up ^ 2) / (18 * xp ^ 2) = 0 := by
        rw [hdp_zero, zero_div]
      rw [hvp_zero, zero_add] at hcs
      have hxr_pos : 0 < xp + xq := by linarith
      have hvq : 0 < (4 * xq ^ 3 - 27 * uq ^ 2) / (18 * xq ^ 2) := by positivity
      have hdr_pos : 0 < 4 * (xp + xq) ^ 3 - 27 * (up + uq) ^ 2 := by
        have hpos : 0 < (4 * (xp + xq) ^ 3 - 27 * (up + uq) ^ 2) / (18 * (xp + xq) ^ 2) := by
          linarith
        have hden : 0 < 18 * (xp + xq) ^ 2 := by positivity
        exact (div_pos_iff_of_pos_right hden).mp hpos
      obtain ⟨_, hΦr⟩ := phi_of_centered_pos_disc (μp + μq) (xp + xq) (up + uq) hxr_pos hdr_pos
      have hval_r_pos : 0 < 18 * (xp + xq) ^ 2 / (4 * (xp + xq) ^ 3 - 27 * (up + uq) ^ 2) := by
        positivity
      rw [hr_eq, hΦr, one_div, ← ENNReal.ofReal_inv_of_pos hval_r_pos, inv_div]
      exact ENNReal.ofReal_le_ofReal hcs

theorem solution : type_of% @Arxiv.«2602.05192».four_3 := by
  intro p q hp_deg hp_card hq_deg hq_card hp_monic hq_monic
  by_cases hq_nd : q.roots.Nodup
  · exact four_3_ordered p q hp_deg hp_card hp_monic hq_deg hq_card hq_monic hq_nd
  · by_cases hp_nd : p.roots.Nodup
    · rw [add_comm, Arxiv.«2602.05192».finiteAdditiveConvolution_comm]
      exact four_3_ordered q p hq_deg hq_card hq_monic hp_deg hp_card hp_monic hp_nd
    · have hΦp : Arxiv.«2602.05192».Φ p = ⊤ := by
        rw [Arxiv.«2602.05192».Φ, if_neg hp_nd]
      have hΦq : Arxiv.«2602.05192».Φ q = ⊤ := by
        rw [Arxiv.«2602.05192».Φ, if_neg hq_nd]
      rw [hΦp, hΦq, div_top, zero_add]
      exact zero_le
end Submission
