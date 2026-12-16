import FormalConjectures.ErdosProblems.«210»
namespace Submission

open Erdos210 EuclideanGeometry Filter
open scoped Classical

private lemma mem_line_of_linear_comb {a b c : ℝ²} {α β : ℝ}
    (hsum : α + β = 1) (hc : α • a + β • b = c) :
    c ∈ line[ℝ, a, b] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨β, ?_⟩
  rw [← hc]
  ext j
  simp [AffineMap.lineMap_apply, show α = 1 - β by linarith]
  ring

private noncomputable def Lval (θ x y z : ℝ) : ℝ :=
  2 * z - Real.cos θ * x + Real.sin θ * y

private noncomputable def projPt (θ x y z : ℝ) : ℝ² :=
  !₂[x / Lval θ x y z, y / Lval θ x y z]

private lemma projPt_mem_line {θ x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ c₁ c₂ : ℝ}
    (hL₁ : Lval θ x₁ y₁ z₁ ≠ 0) (hL₂ : Lval θ x₂ y₂ z₂ ≠ 0) (hL₃ : Lval θ x₃ y₃ z₃ ≠ 0)
    (hx : x₃ = c₁ * x₁ + c₂ * x₂)
    (hy : y₃ = c₁ * y₁ + c₂ * y₂)
    (hz : z₃ = c₁ * z₁ + c₂ * z₂) :
    projPt θ x₃ y₃ z₃ ∈ line[ℝ, projPt θ x₁ y₁ z₁, projPt θ x₂ y₂ z₂] := by
  have hL : Lval θ x₃ y₃ z₃ = c₁ * Lval θ x₁ y₁ z₁ + c₂ * Lval θ x₂ y₂ z₂ := by
    simp only [Lval, hx, hy, hz]; ring
  let α : ℝ := c₁ * Lval θ x₁ y₁ z₁ / Lval θ x₃ y₃ z₃
  let β : ℝ := c₂ * Lval θ x₂ y₂ z₂ / Lval θ x₃ y₃ z₃
  apply mem_line_of_linear_comb (α := α) (β := β)
  · dsimp only [α, β]; field_simp; linarith
  · ext j
    fin_cases j
    · simp [projPt]; dsimp only [α, β]; field_simp; rw [hx]
    · simp [projPt]; dsimp only [α, β]; field_simp; rw [hy]

private noncomputable def θ_val (m : ℕ) : ℝ := Real.pi / (4 * (m : ℝ))
private noncomputable def Px (m : ℕ) (a : Fin m) : ℝ := Real.cos (2 * Real.pi * (a.1 : ℝ) / (m : ℝ))
private noncomputable def Py (m : ℕ) (a : Fin m) : ℝ := Real.sin (2 * Real.pi * (a.1 : ℝ) / (m : ℝ))
private noncomputable def Qx (m : ℕ) (c : Fin m) : ℝ := -Real.sin (Real.pi * (c.1 : ℝ) / (m : ℝ))
private noncomputable def Qy (m : ℕ) (c : Fin m) : ℝ := Real.cos (Real.pi * (c.1 : ℝ) / (m : ℝ))
private noncomputable def Ppt (m : ℕ) (a : Fin m) : ℝ² := projPt (θ_val m) (Px m a) (Py m a) 1
private noncomputable def Qpt (m : ℕ) (c : Fin m) : ℝ² := projPt (θ_val m) (Qx m c) (Qy m c) 0

private lemma LP_pos (m : ℕ) (a : Fin m) : 0 < Lval (θ_val m) (Px m a) (Py m a) 1 := by
  have hcos : Lval (θ_val m) (Px m a) (Py m a) 1 =
      2 - Real.cos (2 * Real.pi * (a.1 : ℝ) / (m : ℝ) + θ_val m) := by
    simp only [Lval, Px, Py, Real.cos_add]
    ring
  rw [hcos]
  have hle := Real.cos_le_one (2 * Real.pi * (a.1 : ℝ) / (m : ℝ) + θ_val m)
  linarith

private lemma LQ_pos {m : ℕ} (hm : 1 ≤ m) (c : Fin m) :
    0 < Lval (θ_val m) (Qx m c) (Qy m c) 0 := by
  have hsin : Lval (θ_val m) (Qx m c) (Qy m c) 0 =
      Real.sin (Real.pi * (c.1 : ℝ) / (m : ℝ) + θ_val m) := by
    simp only [Lval, Qx, Qy, Real.sin_add]
    ring
  rw [hsin]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc_le : (c.1 : ℝ) ≤ (m : ℝ) - 1 := by
    have h1 : (c.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast c.2
    linarith
  have h0 : 0 < Real.pi * (c.1 : ℝ) / (m : ℝ) + θ_val m := by
    have h1 : 0 ≤ Real.pi * (c.1 : ℝ) / (m : ℝ) := by positivity
    have h2 : 0 < θ_val m := by simp only [θ_val]; positivity
    linarith
  have hpi : Real.pi * (c.1 : ℝ) / (m : ℝ) + θ_val m < Real.pi := by
    have h1 : Real.pi * (c.1 : ℝ) / (m : ℝ) ≤ Real.pi * ((m : ℝ) - 1) / (m : ℝ) := by
      gcongr
    have h2 : Real.pi * ((m : ℝ) - 1) / (m : ℝ) + θ_val m =
        Real.pi - 3 * Real.pi / (4 * (m : ℝ)) := by
      simp only [θ_val]
      field_simp
      ring
    have h3 : 0 < 3 * Real.pi / (4 * (m : ℝ)) := by positivity
    linarith
  exact Real.sin_pos_of_pos_of_lt_pi h0 hpi

private lemma Ppt_ne_Qpt {m : ℕ} (hm : 1 ≤ m) (a c : Fin m) : Ppt m a ≠ Qpt m c := by
  intro heq
  have hx := congrArg (fun p : ℝ² => p 0) heq
  have hy := congrArg (fun p : ℝ² => p 1) heq
  simp [Ppt, Qpt, projPt] at hx hy
  have hLP : 0 < Lval (θ_val m) (Px m a) (Py m a) 1 := LP_pos m a
  have hLQ : 0 < Lval (θ_val m) (Qx m c) (Qy m c) 0 := LQ_pos hm c
  have hLP_eq : 2 / Lval (θ_val m) (Px m a) (Py m a) 1 -
      Real.cos (θ_val m) * (Px m a / Lval (θ_val m) (Px m a) (Py m a) 1) +
      Real.sin (θ_val m) * (Py m a / Lval (θ_val m) (Px m a) (Py m a) 1) = 1 := by
    have hdef : Lval (θ_val m) (Px m a) (Py m a) 1 =
        2 * 1 - Real.cos (θ_val m) * Px m a + Real.sin (θ_val m) * Py m a := rfl
    have hne : Lval (θ_val m) (Px m a) (Py m a) 1 ≠ 0 := ne_of_gt hLP
    field_simp
    linarith
  have hLQ_eq : - Real.cos (θ_val m) * (Qx m c / Lval (θ_val m) (Qx m c) (Qy m c) 0) +
      Real.sin (θ_val m) * (Qy m c / Lval (θ_val m) (Qx m c) (Qy m c) 0) = 1 := by
    have hdef : Lval (θ_val m) (Qx m c) (Qy m c) 0 =
        2 * 0 - Real.cos (θ_val m) * Qx m c + Real.sin (θ_val m) * Qy m c := rfl
    have hne : Lval (θ_val m) (Qx m c) (Qy m c) 0 ≠ 0 := ne_of_gt hLQ
    field_simp
    linarith
  rw [hx, hy] at hLP_eq
  have h2 : 2 / Lval (θ_val m) (Px m a) (Py m a) 1 = 0 := by linarith
  have hpos : 0 < 2 / Lval (θ_val m) (Px m a) (Py m a) 1 := div_pos zero_lt_two hLP
  linarith

private lemma Ppt_injective {m : ℕ} (hm : 1 ≤ m) : Function.Injective (Ppt m) := by
  intro a b heq
  have hx := congrArg (fun p : ℝ² => p 0) heq
  have hy := congrArg (fun p : ℝ² => p 1) heq
  simp [Ppt, projPt] at hx hy
  have hLPa : 0 < Lval (θ_val m) (Px m a) (Py m a) 1 := LP_pos m a
  have hLPb : 0 < Lval (θ_val m) (Px m b) (Py m b) 1 := LP_pos m b
  have hL_eq : ∀ u : Fin m, 2 / Lval (θ_val m) (Px m u) (Py m u) 1 -
      Real.cos (θ_val m) * (Px m u / Lval (θ_val m) (Px m u) (Py m u) 1) +
      Real.sin (θ_val m) * (Py m u / Lval (θ_val m) (Px m u) (Py m u) 1) = 1 := by
    intro u
    have hdef : Lval (θ_val m) (Px m u) (Py m u) 1 =
        2 * 1 - Real.cos (θ_val m) * Px m u + Real.sin (θ_val m) * Py m u := rfl
    have hne : Lval (θ_val m) (Px m u) (Py m u) 1 ≠ 0 := ne_of_gt (LP_pos m u)
    field_simp
    linarith
  have ha1 := hL_eq a
  have hb1 := hL_eq b
  rw [hx, hy] at ha1
  have hdiv : 2 / Lval (θ_val m) (Px m a) (Py m a) 1 = 2 / Lval (θ_val m) (Px m b) (Py m b) 1 := by
    linarith
  have hL_same : Lval (θ_val m) (Px m a) (Py m a) 1 = Lval (θ_val m) (Px m b) (Py m b) 1 := by
    have ha_ne : Lval (θ_val m) (Px m a) (Py m a) 1 ≠ 0 := ne_of_gt hLPa
    have hb_ne : Lval (θ_val m) (Px m b) (Py m b) 1 ≠ 0 := ne_of_gt hLPb
    field_simp at hdiv
    linarith
  have hPx : Px m a = Px m b := by
    have ha_ne : Lval (θ_val m) (Px m a) (Py m a) 1 ≠ 0 := ne_of_gt hLPa
    rw [hL_same] at hx
    exact (div_left_inj' (hL_same ▸ ha_ne)).mp hx
  have hPy : Py m a = Py m b := by
    have ha_ne : Lval (θ_val m) (Px m a) (Py m a) 1 ≠ 0 := ne_of_gt hLPa
    rw [hL_same] at hy
    exact (div_left_inj' (hL_same ▸ ha_ne)).mp hy
  have hcos_sub : Real.cos (2 * Real.pi * (b.1 : ℝ) / (m : ℝ) - 2 * Real.pi * (a.1 : ℝ) / (m : ℝ)) = 1 := by
    rw [Real.cos_sub]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * (a.1 : ℝ) / (m : ℝ))
    have hx' : Real.cos (2 * Real.pi * (a.1 : ℝ) / (m : ℝ)) = Real.cos (2 * Real.pi * (b.1 : ℝ) / (m : ℝ)) := hPx
    have hy' : Real.sin (2 * Real.pi * (a.1 : ℝ) / (m : ℝ)) = Real.sin (2 * Real.pi * (b.1 : ℝ) / (m : ℝ)) := hPy
    rw [← hx', ← hy', ← sq, ← sq]
    linarith [hsc]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rcases lt_trichotomy a.1 b.1 with hab | hab | hba
  · exfalso
    let x := Real.pi * ((b.1 : ℝ) - (a.1 : ℝ)) / (m : ℝ)
    have hx0 : 0 < x := by
      have : (a.1 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hab
      dsimp only [x]; positivity
    have hxpi : x < Real.pi := by
      have hb1 : (b.1 : ℝ) < (m : ℝ) := by exact_mod_cast b.2
      have ha0 : (0 : ℝ) ≤ (a.1 : ℝ) := Nat.cast_nonneg _
      have hsub : (b.1 : ℝ) - (a.1 : ℝ) < (m : ℝ) := by linarith
      dsimp only [x]
      rw [div_lt_iff₀ hm_pos]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
    have h2x : 2 * x = 2 * Real.pi * (b.1 : ℝ) / (m : ℝ) - 2 * Real.pi * (a.1 : ℝ) / (m : ℝ) := by
      dsimp only [x]; ring
    have hcos2 : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
      rw [two_mul, Real.cos_add]
      have hsc := Real.sin_sq_add_cos_sq x
      linarith
    rw [h2x, hcos_sub] at hcos2
    nlinarith
  · exact Fin.ext hab
  · exfalso
    let x := Real.pi * ((a.1 : ℝ) - (b.1 : ℝ)) / (m : ℝ)
    have hx0 : 0 < x := by
      have : (b.1 : ℝ) < (a.1 : ℝ) := by exact_mod_cast hba
      dsimp only [x]; positivity
    have hxpi : x < Real.pi := by
      have ha1 : (a.1 : ℝ) < (m : ℝ) := by exact_mod_cast a.2
      have hb0 : (0 : ℝ) ≤ (b.1 : ℝ) := Nat.cast_nonneg _
      have hsub : (a.1 : ℝ) - (b.1 : ℝ) < (m : ℝ) := by linarith
      dsimp only [x]
      rw [div_lt_iff₀ hm_pos]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
    have h2x : 2 * x = -(2 * Real.pi * (b.1 : ℝ) / (m : ℝ) - 2 * Real.pi * (a.1 : ℝ) / (m : ℝ)) := by
      dsimp only [x]; ring
    have hcos2 : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
      rw [two_mul, Real.cos_add]
      have hsc := Real.sin_sq_add_cos_sq x
      linarith
    rw [h2x, Real.cos_neg, hcos_sub] at hcos2
    nlinarith

private lemma Qpt_injective {m : ℕ} (hm : 1 ≤ m) : Function.Injective (Qpt m) := by
  intro c d heq
  have hx := congrArg (fun p : ℝ² => p 0) heq
  have hy := congrArg (fun p : ℝ² => p 1) heq
  simp [Qpt, projPt] at hx hy
  have hLQc : 0 < Lval (θ_val m) (Qx m c) (Qy m c) 0 := LQ_pos hm c
  have hLQd : 0 < Lval (θ_val m) (Qx m d) (Qy m d) 0 := LQ_pos hm d
  let r := Lval (θ_val m) (Qx m c) (Qy m c) 0 / Lval (θ_val m) (Qx m d) (Qy m d) 0
  have hr_pos : 0 < r := div_pos hLQc hLQd
  have hQx : Qx m c = r * Qx m d := by
    have hc_ne : Lval (θ_val m) (Qx m c) (Qy m c) 0 ≠ 0 := ne_of_gt hLQc
    have hd_ne : Lval (θ_val m) (Qx m d) (Qy m d) 0 ≠ 0 := ne_of_gt hLQd
    dsimp only [r]
    field_simp at hx ⊢
    linarith
  have hQy : Qy m c = r * Qy m d := by
    have hc_ne : Lval (θ_val m) (Qx m c) (Qy m c) 0 ≠ 0 := ne_of_gt hLQc
    have hd_ne : Lval (θ_val m) (Qx m d) (Qy m d) 0 ≠ 0 := ne_of_gt hLQd
    dsimp only [r]
    field_simp at hy ⊢
    linarith
  have hnorm_c : Qx m c ^ 2 + Qy m c ^ 2 = 1 := by
    simp only [Qx, Qy, neg_sq]
    exact Real.sin_sq_add_cos_sq _
  have hnorm_d : Qx m d ^ 2 + Qy m d ^ 2 = 1 := by
    simp only [Qx, Qy, neg_sq]
    exact Real.sin_sq_add_cos_sq _
  have hr2 : r ^ 2 = 1 := by
    have h1 : Qx m c ^ 2 + Qy m c ^ 2 = r ^ 2 * (Qx m d ^ 2 + Qy m d ^ 2) := by
      rw [hQx, hQy]; ring
    rw [hnorm_c, hnorm_d, mul_one] at h1
    exact h1.symm
  have hr1 : r = 1 := by
    have hfact : (r - 1) * (r + 1) = 0 := by
      calc (r - 1) * (r + 1) = r ^ 2 - 1 := by ring
        _ = 0 := by linarith [hr2]
    rcases mul_eq_zero.mp hfact with h | h <;> linarith
  rw [hr1, one_mul] at hQx hQy
  have hcos_sub : Real.cos (Real.pi * (d.1 : ℝ) / (m : ℝ) - Real.pi * (c.1 : ℝ) / (m : ℝ)) = 1 := by
    rw [Real.cos_sub]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * (c.1 : ℝ) / (m : ℝ))
    have hx' : Real.sin (Real.pi * (c.1 : ℝ) / (m : ℝ)) = Real.sin (Real.pi * (d.1 : ℝ) / (m : ℝ)) := by
      simp only [Qx] at hQx; linarith
    have hy' : Real.cos (Real.pi * (c.1 : ℝ) / (m : ℝ)) = Real.cos (Real.pi * (d.1 : ℝ) / (m : ℝ)) := hQy
    rw [← hx', ← hy', ← sq, ← sq]
    linarith [hsc]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rcases lt_trichotomy c.1 d.1 with hcd | hcd | hdc
  · exfalso
    let x := Real.pi * ((d.1 : ℝ) - (c.1 : ℝ)) / (2 * (m : ℝ))
    have hx0 : 0 < x := by
      have : (c.1 : ℝ) < (d.1 : ℝ) := by exact_mod_cast hcd
      dsimp only [x]; positivity
    have hxpi : x < Real.pi := by
      have hd1 : (d.1 : ℝ) < (m : ℝ) := by exact_mod_cast d.2
      have hc0 : (0 : ℝ) ≤ (c.1 : ℝ) := Nat.cast_nonneg _
      have hsub : (d.1 : ℝ) - (c.1 : ℝ) < (m : ℝ) := by linarith
      dsimp only [x]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
    have h2x : 2 * x = Real.pi * (d.1 : ℝ) / (m : ℝ) - Real.pi * (c.1 : ℝ) / (m : ℝ) := by
      dsimp only [x]; ring
    have hcos2 : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
      rw [two_mul, Real.cos_add]
      have hsc := Real.sin_sq_add_cos_sq x
      linarith
    rw [h2x, hcos_sub] at hcos2
    nlinarith
  · exact Fin.ext hcd
  · exfalso
    let x := Real.pi * ((c.1 : ℝ) - (d.1 : ℝ)) / (2 * (m : ℝ))
    have hx0 : 0 < x := by
      have : (d.1 : ℝ) < (c.1 : ℝ) := by exact_mod_cast hdc
      dsimp only [x]; positivity
    have hxpi : x < Real.pi := by
      have hc1 : (c.1 : ℝ) < (m : ℝ) := by exact_mod_cast c.2
      have hd0 : (0 : ℝ) ≤ (d.1 : ℝ) := Nat.cast_nonneg _
      have hsub : (c.1 : ℝ) - (d.1 : ℝ) < (m : ℝ) := by linarith
      dsimp only [x]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
    have h2x : 2 * x = -(Real.pi * (d.1 : ℝ) / (m : ℝ) - Real.pi * (c.1 : ℝ) / (m : ℝ)) := by
      dsimp only [x]; ring
    have hcos2 : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
      rw [two_mul, Real.cos_add]
      have hsc := Real.sin_sq_add_cos_sq x
      linarith
    rw [h2x, Real.cos_neg, hcos_sub] at hcos2
    nlinarith

private noncomputable def configSet (m : ℕ) : Finset ℝ² :=
  (Finset.univ.image (Ppt m)) ∪ (Finset.univ.image (Qpt m))

private lemma configSet_card {m : ℕ} (hm : 1 ≤ m) : (configSet m).card = 2 * m := by
  have hdisj : Disjoint (Finset.univ.image (Ppt m)) (Finset.univ.image (Qpt m)) := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxP
    obtain ⟨c, _, heq⟩ := Finset.mem_image.mp hxQ
    exact Ppt_ne_Qpt hm a c heq.symm
  rw [configSet, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Ppt_injective hm),
    Finset.card_image_of_injective _ (Qpt_injective hm),
    Finset.card_fin]
  omega

private lemma configSet_not_collinear {m : ℕ} (hm : 3 ≤ m) :
    ¬ Collinear ℝ (configSet m : Set ℝ²) := by
  intro hcol
  let a₀ : Fin m := ⟨0, by omega⟩
  let a₁ : Fin m := ⟨1, by omega⟩
  let a₂ : Fin m := ⟨2, by omega⟩
  have hmem : ∀ a : Fin m, Ppt m a ∈ (configSet m : Set ℝ²) := fun a =>
    Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hne : Ppt m a₀ ≠ Ppt m a₁ := by
    intro h
    have := Ppt_injective (by omega) h
    have := congrArg Fin.val this
    simp [a₀, a₁] at this
  have hline : Ppt m a₂ ∈ line[ℝ, Ppt m a₀, Ppt m a₁] :=
    hcol.mem_affineSpan_of_mem_of_ne (hmem a₀) (hmem a₁) (hmem a₂) hne
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
  have hx := congrArg (fun p : ℝ² => p 0) ht
  have hy := congrArg (fun p : ℝ² => p 1) ht
  simp [AffineMap.lineMap_apply, Ppt, projPt] at hx hy
  let L₀ := Lval (θ_val m) (Px m a₀) (Py m a₀) 1
  let L₁ := Lval (θ_val m) (Px m a₁) (Py m a₁) 1
  let L₂ := Lval (θ_val m) (Px m a₂) (Py m a₂) 1
  have hL₀ : L₀ ≠ 0 := ne_of_gt (LP_pos m a₀)
  have hL₁ : L₁ ≠ 0 := ne_of_gt (LP_pos m a₁)
  have hL₂ : L₂ ≠ 0 := ne_of_gt (LP_pos m a₂)
  let α : ℝ := (1 - t) * L₂ / L₀
  let β : ℝ := t * L₂ / L₁
  have hPx_comb : Px m a₂ = α * Px m a₀ + β * Px m a₁ := by
    dsimp only [α, β]
    change t * (Px m a₁ / L₁ - Px m a₀ / L₀) + Px m a₀ / L₀ = Px m a₂ / L₂ at hx
    field_simp at hx ⊢
    linarith
  have hPy_comb : Py m a₂ = α * Py m a₀ + β * Py m a₁ := by
    dsimp only [α, β]
    change t * (Py m a₁ / L₁ - Py m a₀ / L₀) + Py m a₀ / L₀ = Py m a₂ / L₂ at hy
    field_simp at hy ⊢
    linarith
  have hPz_comb : (1 : ℝ) = α * 1 + β * 1 := by
    have hLsum : L₂ = α * L₀ + β * L₁ := by
      dsimp only [α, β]
      field_simp
      ring
    have h0 : L₀ = 2 * 1 - Real.cos (θ_val m) * Px m a₀ + Real.sin (θ_val m) * Py m a₀ := rfl
    have h1 : L₁ = 2 * 1 - Real.cos (θ_val m) * Px m a₁ + Real.sin (θ_val m) * Py m a₁ := rfl
    have h2 : L₂ = 2 * 1 - Real.cos (θ_val m) * Px m a₂ + Real.sin (θ_val m) * Py m a₂ := rfl
    rw [h2, h0, h1, hPx_comb, hPy_comb] at hLsum
    linarith
  let δ : ℝ := 2 * Real.pi / (m : ℝ)
  have hdot₀ : Real.cos (δ / 2) * Px m a₀ + Real.sin (δ / 2) * Py m a₀ - Real.cos (δ / 2) * 1 = 0 := by
    simp [Px, Py, a₀]
  have hdot₁ : Real.cos (δ / 2) * Px m a₁ + Real.sin (δ / 2) * Py m a₁ - Real.cos (δ / 2) * 1 = 0 := by
    have h1 : 2 * Real.pi * (a₁.1 : ℝ) / (m : ℝ) = δ := by simp [a₁, δ]
    simp only [Px, Py, h1]
    have hcomb : Real.cos (δ / 2) * Real.cos δ + Real.sin (δ / 2) * Real.sin δ =
        Real.cos (δ - δ / 2) := by rw [Real.cos_sub]; ring
    rw [hcomb, show δ - δ / 2 = δ / 2 by ring, mul_one, sub_self]
  have hdot₂ : Real.cos (δ / 2) * Px m a₂ + Real.sin (δ / 2) * Py m a₂ - Real.cos (δ / 2) * 1 =
      -2 * Real.sin δ * Real.sin (δ / 2) := by
    have h2 : 2 * Real.pi * (a₂.1 : ℝ) / (m : ℝ) = 2 * δ := by
      simp [a₂, δ]; ring
    simp only [Px, Py, h2]
    have hcomb : Real.cos (δ / 2) * Real.cos (2 * δ) + Real.sin (δ / 2) * Real.sin (2 * δ) =
        Real.cos (δ + δ / 2) := by
      rw [show δ + δ / 2 = 2 * δ - δ / 2 by ring, Real.cos_sub]; ring
    have hcos_half : Real.cos (δ / 2) = Real.cos (δ - δ / 2) := by
      rw [show δ - δ / 2 = δ / 2 by ring]
    rw [hcomb, mul_one, hcos_half, Real.cos_add, Real.cos_sub]
    ring
  have hzero : Real.cos (δ / 2) * Px m a₂ + Real.sin (δ / 2) * Py m a₂ - Real.cos (δ / 2) * 1 = 0 := by
    rw [hPx_comb, hPy_comb]
    linear_combination α * hdot₀ + β * hdot₁ - Real.cos (δ / 2) * hPz_comb
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδpi : δ < Real.pi := by
    dsimp only [δ]
    rw [div_lt_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  have hδ2_0 : 0 < δ / 2 := by positivity
  have hδ2_pi : δ / 2 < Real.pi := by linarith
  have hs1 : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδpi
  have hs2 : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi hδ2_0 hδ2_pi
  have hneg : -2 * Real.sin δ * Real.sin (δ / 2) = 0 := hdot₂.symm.trans hzero
  nlinarith

private lemma chord_relation {m : ℕ} (hm : 1 ≤ m) (a b : Fin m) :
    let c : Fin m := ⟨(a.1 + b.1) % m, Nat.mod_lt _ hm⟩
    let s : ℝ := if a.1 + b.1 < m then 1 else -1
    let lam : ℝ := 2 * s * Real.sin (Real.pi * ((b.1 : ℝ) - (a.1 : ℝ)) / (m : ℝ))
    Px m b = Px m a + lam * Qx m c ∧
    Py m b = Py m a + lam * Qy m c := by
  intro c s lam
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs_sin : s * Real.sin (Real.pi * (c.1 : ℝ) / (m : ℝ)) =
      Real.sin (Real.pi * ((a.1 : ℝ) + (b.1 : ℝ)) / (m : ℝ)) := by
    by_cases hlt : a.1 + b.1 < m
    · have hc : c.1 = a.1 + b.1 := Nat.mod_eq_of_lt hlt
      have hs : s = 1 := if_pos hlt
      rw [hs, one_mul, hc]
      push_cast
      rfl
    · have hle : m ≤ a.1 + b.1 := le_of_not_gt hlt
      have hlt2 : a.1 + b.1 < 2 * m := by omega
      have hc : c.1 = a.1 + b.1 - m := by
        dsimp only [c]
        have hsum : a.1 + b.1 = (a.1 + b.1 - m) + m := by omega
        conv_lhs => rw [hsum]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hs : s = -1 := if_neg hlt
      rw [hs]
      have harg : Real.pi * ((a.1 : ℝ) + (b.1 : ℝ)) / (m : ℝ) =
          Real.pi * (c.1 : ℝ) / (m : ℝ) + Real.pi := by
        have hc_r : (c.1 : ℝ) = (a.1 : ℝ) + (b.1 : ℝ) - (m : ℝ) := by
          rw [hc]
          have : (a.1 : ℝ) + (b.1 : ℝ) - (m : ℝ) = ((a.1 + b.1 - m : ℕ) : ℝ) := by
            rw [Nat.cast_sub hle, Nat.cast_add]
          linarith
        rw [hc_r]
        field_simp
        ring
      rw [harg, Real.sin_add_pi]
      ring
  have hs_cos : s * Real.cos (Real.pi * (c.1 : ℝ) / (m : ℝ)) =
      Real.cos (Real.pi * ((a.1 : ℝ) + (b.1 : ℝ)) / (m : ℝ)) := by
    by_cases hlt : a.1 + b.1 < m
    · have hc : c.1 = a.1 + b.1 := Nat.mod_eq_of_lt hlt
      have hs : s = 1 := if_pos hlt
      rw [hs, one_mul, hc]
      push_cast
      rfl
    · have hle : m ≤ a.1 + b.1 := le_of_not_gt hlt
      have hc : c.1 = a.1 + b.1 - m := by
        dsimp only [c]
        have hsum : a.1 + b.1 = (a.1 + b.1 - m) + m := by omega
        conv_lhs => rw [hsum]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hs : s = -1 := if_neg hlt
      rw [hs]
      have harg : Real.pi * ((a.1 : ℝ) + (b.1 : ℝ)) / (m : ℝ) =
          Real.pi * (c.1 : ℝ) / (m : ℝ) + Real.pi := by
        have hc_r : (c.1 : ℝ) = (a.1 : ℝ) + (b.1 : ℝ) - (m : ℝ) := by
          rw [hc, Nat.cast_sub hle, Nat.cast_add]
        rw [hc_r]
        field_simp
        ring
      rw [harg, Real.cos_add_pi]
      ring
  let u := Real.pi * ((a.1 : ℝ) + (b.1 : ℝ)) / (m : ℝ)
  let v := Real.pi * ((b.1 : ℝ) - (a.1 : ℝ)) / (m : ℝ)
  have hu1 : 2 * Real.pi * (b.1 : ℝ) / (m : ℝ) = u + v := by dsimp only [u, v]; ring
  have hu2 : 2 * Real.pi * (a.1 : ℝ) / (m : ℝ) = u - v := by dsimp only [u, v]; ring
  constructor
  · simp only [Px, Qx, hu1, hu2, Real.cos_add, Real.cos_sub]
    have hlam : lam * (-Real.sin (Real.pi * (c.1 : ℝ) / (m : ℝ))) =
        -2 * Real.sin v * (s * Real.sin (Real.pi * (c.1 : ℝ) / (m : ℝ))) := by
      dsimp only [lam, v]; ring
    rw [hlam, hs_sin]
    dsimp only [u]
    ring
  · simp only [Py, Qy, hu1, hu2, Real.sin_add, Real.sin_sub]
    have hlam : lam * Real.cos (Real.pi * (c.1 : ℝ) / (m : ℝ)) =
        2 * Real.sin v * (s * Real.cos (Real.pi * (c.1 : ℝ) / (m : ℝ))) := by
      dsimp only [lam, v]; ring
    rw [hlam, hs_cos]
    dsimp only [u]
    ring

private lemma sin_diff_ne_zero {m : ℕ} (hm : 1 ≤ m) {a b : Fin m} (hab : a ≠ b) :
    Real.sin (Real.pi * ((b.1 : ℝ) - (a.1 : ℝ)) / (m : ℝ)) ≠ 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hx0 : 0 < Real.pi * ((b.1 : ℝ) - (a.1 : ℝ)) / (m : ℝ) := by
      have : (a.1 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hlt
      positivity
    have hxpi : Real.pi * ((b.1 : ℝ) - (a.1 : ℝ)) / (m : ℝ) < Real.pi := by
      have hb1 : (b.1 : ℝ) < (m : ℝ) := by exact_mod_cast b.2
      have ha0 : (0 : ℝ) ≤ (a.1 : ℝ) := Nat.cast_nonneg _
      rw [div_lt_iff₀ hm_pos]
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hx0 hxpi)
  · have hx0 : 0 < Real.pi * ((a.1 : ℝ) - (b.1 : ℝ)) / (m : ℝ) := by
      have : (b.1 : ℝ) < (a.1 : ℝ) := by exact_mod_cast hgt
      positivity
    have hxpi : Real.pi * ((a.1 : ℝ) - (b.1 : ℝ)) / (m : ℝ) < Real.pi := by
      have ha1 : (a.1 : ℝ) < (m : ℝ) := by exact_mod_cast a.2
      have hb0 : (0 : ℝ) ≤ (b.1 : ℝ) := Nat.cast_nonneg _
      rw [div_lt_iff₀ hm_pos]
      nlinarith [Real.pi_pos]
    have hpos := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
    have hneg : Real.pi * ((b.1 : ℝ) - (a.1 : ℝ)) / (m : ℝ) =
        -(Real.pi * ((a.1 : ℝ) - (b.1 : ℝ)) / (m : ℝ)) := by ring
    rw [hneg, Real.sin_neg]
    linarith

private lemma P_P_Q_collinear {m : ℕ} (hm : 1 ≤ m) {a b : Fin m} (hab : a ≠ b) :
    Qpt m ⟨(a.1 + b.1) % m, Nat.mod_lt _ hm⟩ ∈ line[ℝ, Ppt m a, Ppt m b] := by
  let c : Fin m := ⟨(a.1 + b.1) % m, Nat.mod_lt _ hm⟩
  let s : ℝ := if a.1 + b.1 < m then 1 else -1
  let lam : ℝ := 2 * s * Real.sin (Real.pi * ((b.1 : ℝ) - (a.1 : ℝ)) / (m : ℝ))
  have hrel := chord_relation hm a b
  have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
  have hlam_ne : lam ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hs_ne) (sin_diff_ne_zero hm hab)
  apply projPt_mem_line (ne_of_gt (LP_pos m a)) (ne_of_gt (LP_pos m b)) (ne_of_gt (LQ_pos hm c))
    (c₁ := -lam⁻¹) (c₂ := lam⁻¹)
  · have hx := hrel.1
    change Px m b = Px m a + lam * Qx m c at hx
    field_simp
    linarith
  · have hy := hrel.2
    change Py m b = Py m a + lam * Qy m c at hy
    field_simp
    linarith
  · ring

private lemma P_Q_P_collinear {m : ℕ} (hm : 1 ≤ m) (a c : Fin m) :
    let b : Fin m := ⟨(c.1 + m - a.1) % m, Nat.mod_lt _ hm⟩
    Ppt m b ∈ line[ℝ, Ppt m a, Qpt m c] := by
  intro b
  let c' : Fin m := ⟨(a.1 + b.1) % m, Nat.mod_lt _ hm⟩
  have hcc' : c' = c := by
    apply Fin.ext
    dsimp only [c', b]
    have hle : a.1 ≤ c.1 + m := by omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : a.1 + (c.1 + m - a.1) = c.1 + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt c.2]
  have hrel := chord_relation hm a b
  let s : ℝ := if a.1 + b.1 < m then 1 else -1
  let lam : ℝ := 2 * s * Real.sin (Real.pi * ((b.1 : ℝ) - (a.1 : ℝ)) / (m : ℝ))
  have hx : Px m b = Px m a + lam * Qx m c := by
    have h1 := hrel.1
    change Px m b = Px m a + lam * Qx m c' at h1
    rwa [hcc'] at h1
  have hy : Py m b = Py m a + lam * Qy m c := by
    have h2 := hrel.2
    change Py m b = Py m a + lam * Qy m c' at h2
    rwa [hcc'] at h2
  apply projPt_mem_line (ne_of_gt (LP_pos m a)) (ne_of_gt (LQ_pos hm c)) (ne_of_gt (LP_pos m b))
    (c₁ := 1) (c₂ := lam)
  · simp [hx]
  · simp [hy]
  · ring

private lemma Q_Q_Q_collinear {m : ℕ} (hm : 3 ≤ m) {c d : Fin m} (hcd : c ≠ d) :
    ∃ e : Fin m, e ≠ c ∧ e ≠ d ∧ Qpt m e ∈ line[ℝ, Qpt m c, Qpt m d] := by
  let S : Finset (Fin m) := (Finset.univ.erase c).erase d
  have hS : 1 ≤ S.card := by
    have hdc : d ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_univ d⟩
    rw [Finset.card_erase_of_mem hdc, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_fin]
    omega
  obtain ⟨e, heS⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hed : e ≠ d := (Finset.mem_erase.mp heS).1
  have hec : e ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp heS).2).1
  refine ⟨e, hec, hed, ?_⟩
  let α := Real.pi * (c.1 : ℝ) / (m : ℝ)
  let β := Real.pi * (d.1 : ℝ) / (m : ℝ)
  let γ := Real.pi * (e.1 : ℝ) / (m : ℝ)
  have hsin_ne : Real.sin (β - α) ≠ 0 := by
    have hba : β - α = Real.pi * ((d.1 : ℝ) - (c.1 : ℝ)) / (m : ℝ) := by
      dsimp only [α, β]; ring
    rw [hba]
    exact sin_diff_ne_zero (by omega) hcd
  let c₁ := Real.sin (β - γ) / Real.sin (β - α)
  let c₂ := Real.sin (γ - α) / Real.sin (β - α)
  apply projPt_mem_line (ne_of_gt (LQ_pos (by omega) c)) (ne_of_gt (LQ_pos (by omega) d))
    (ne_of_gt (LQ_pos (by omega) e)) (c₁ := c₁) (c₂ := c₂)
  · simp only [Qx]
    change -Real.sin γ = c₁ * (-Real.sin α) + c₂ * (-Real.sin β)
    dsimp only [c₁, c₂]
    field_simp
    rw [Real.sin_sub β γ, Real.sin_sub γ α, Real.sin_sub β α]
    ring
  · simp only [Qy]
    change Real.cos γ = c₁ * Real.cos α + c₂ * Real.cos β
    dsimp only [c₁, c₂]
    field_simp
    rw [Real.sin_sub β γ, Real.sin_sub γ α, Real.sin_sub β α]
    ring
  · ring

private lemma not_mem_ordinaryLines_of_three_mem {S : Finset ℝ²} {a b c : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcL : c ∈ line[ℝ, a, b]) :
    line[ℝ, a, b] ∉ ordinaryLines S := by
  intro hL
  have h2 := (mem_ordinaryLines.mp hL).2
  have hsub : ({a, b, c} : Finset ℝ²) ⊆ S.filter (· ∈ line[ℝ, a, b]) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    rcases hx with rfl | rfl | rfl
    · exact ⟨ha, subset_affineSpan ℝ _ (by simp)⟩
    · exact ⟨hb, subset_affineSpan ℝ _ (by simp)⟩
    · exact ⟨hc, hcL⟩
  have hcard : ({a, b, c} : Finset ℝ²).card = 3 := by
    have hnot : a ∉ ({b, c} : Finset ℝ²) := by simp [hab, hac]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hbc]
  have hle := Finset.card_le_card hsub
  omega

private lemma ordinaryLines_configSet_subset {m : ℕ} (hm : 3 ≤ m) :
    ordinaryLines (configSet m) ⊆
      Finset.univ.image (fun a : Fin m =>
        line[ℝ, Ppt m a, Qpt m ⟨(2 * a.1) % m, Nat.mod_lt _ (by omega)⟩]) := by
  intro L hL
  obtain ⟨⟨x, hx, y, hy, hxy, rfl⟩, _⟩ := mem_ordinaryLines.mp hL
  have hmemP : ∀ a : Fin m, Ppt m a ∈ configSet m := fun a =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have hmemQ : ∀ c : Fin m, Qpt m c ∈ configSet m := fun c =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))
  simp only [configSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
  rcases hx with ⟨a, rfl⟩ | ⟨c, rfl⟩
  · rcases hy with ⟨b, rfl⟩ | ⟨c, rfl⟩
    · exfalso
      have hab : a ≠ b := fun h => hxy (congrArg (Ppt m) h)
      let c' : Fin m := ⟨(a.1 + b.1) % m, Nat.mod_lt _ (by omega)⟩
      exact not_mem_ordinaryLines_of_three_mem (hmemP a) (hmemP b) (hmemQ c')
        hxy (Ppt_ne_Qpt (by omega) a c') (Ppt_ne_Qpt (by omega) b c')
        (P_P_Q_collinear (by omega) hab) hL
    · by_cases hc : c.1 = (2 * a.1) % m
      · have hceq : c = ⟨(2 * a.1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hc
        rw [hceq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      · exfalso
        let b : Fin m := ⟨(c.1 + m - a.1) % m, Nat.mod_lt _ (by omega)⟩
        have hba : b ≠ a := by
          intro h
          have hb1 : b.1 = a.1 := congrArg Fin.val h
          have ha2 : (a.1 + b.1) % m = (2 * a.1) % m := by rw [hb1, two_mul]
          have h1 : (a.1 + b.1) % m = c.1 := by
            dsimp only [b]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have heq : a.1 + (c.1 + m - a.1) = c.1 + m := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt c.2]
          exact hc (h1.symm.trans ha2)
        have hPba : Ppt m a ≠ Ppt m b := fun h => hba (Ppt_injective (by omega) h).symm
        have hPbc : Qpt m c ≠ Ppt m b := (Ppt_ne_Qpt (by omega) b c).symm
        exact not_mem_ordinaryLines_of_three_mem (hmemP a) (hmemQ c) (hmemP b)
          hxy hPba hPbc (P_Q_P_collinear (by omega) a c) hL
  · rcases hy with ⟨a, rfl⟩ | ⟨d, rfl⟩
    · by_cases hc : c.1 = (2 * a.1) % m
      · have hceq : c = ⟨(2 * a.1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hc
        rw [hceq, AffineSubspace.affineSpan_pair_comm]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      · exfalso
        let b : Fin m := ⟨(c.1 + m - a.1) % m, Nat.mod_lt _ (by omega)⟩
        have hba : b ≠ a := by
          intro h
          have hb1 : b.1 = a.1 := congrArg Fin.val h
          have ha2 : (a.1 + b.1) % m = (2 * a.1) % m := by rw [hb1, two_mul]
          have h1 : (a.1 + b.1) % m = c.1 := by
            dsimp only [b]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have heq : a.1 + (c.1 + m - a.1) = c.1 + m := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt c.2]
          exact hc (h1.symm.trans ha2)
        have hPba : Ppt m a ≠ Ppt m b := fun h => hba (Ppt_injective (by omega) h).symm
        have hPbc : Qpt m c ≠ Ppt m b := (Ppt_ne_Qpt (by omega) b c).symm
        have hcol := P_Q_P_collinear (by omega) a c
        rw [AffineSubspace.affineSpan_pair_comm] at hcol
        exact not_mem_ordinaryLines_of_three_mem (hmemQ c) (hmemP a) (hmemP b)
          hxy hPbc hPba hcol hL
    · exfalso
      have hcd : c ≠ d := fun h => hxy (congrArg (Qpt m) h)
      obtain ⟨e, hec, hed, hecol⟩ := Q_Q_Q_collinear hm hcd
      have hce : Qpt m c ≠ Qpt m e := fun h => hec (Qpt_injective (by omega) h).symm
      have hde : Qpt m d ≠ Qpt m e := fun h => hed (Qpt_injective (by omega) h).symm
      exact not_mem_ordinaryLines_of_three_mem (hmemQ c) (hmemQ d) (hmemQ e)
        hxy hce hde hecol hL

theorem solution : type_of% @Erdos210.erdos_210.variants.even_upper_bound := by
  filter_upwards [eventually_ge_atTop 6] with n hn heven
  rcases heven with ⟨m, rfl⟩
  have hm : 3 ≤ m := by omega
  have hcard : (configSet m).card = m + m := by
    rw [configSet_card (by omega), two_mul]
  have hf := f_le hcard (configSet_not_collinear hm)
  have hord : (ordinaryLines (configSet m)).card ≤ m := by
    calc (ordinaryLines (configSet m)).card
        ≤ (Finset.univ.image (fun a : Fin m =>
            line[ℝ, Ppt m a, Qpt m ⟨(2 * a.1) % m, Nat.mod_lt _ (by omega)⟩])).card :=
          Finset.card_le_card (ordinaryLines_configSet_subset hm)
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := Finset.card_fin m
  omega

end Submission
