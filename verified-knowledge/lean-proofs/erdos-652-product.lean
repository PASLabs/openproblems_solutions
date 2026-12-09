import FormalConjectures.ErdosProblems.«652»

namespace Submission

open scoped Classical EuclideanGeometry

private lemma card_le_two {α : Type*} [DecidableEq α] (F : Finset α)
    (h : ∀ x₁ ∈ F, ∀ x₂ ∈ F, ∀ x₃ ∈ F, x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃) :
    F.card ≤ 2 := by
  by_contra hlt
  have h3 : 3 ≤ F.card := by omega
  have hpos1 : 0 < F.card := by omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp hpos1
  have hpos2 : 0 < (F.erase x₁).card := by
    rw [Finset.card_erase_of_mem hx₁]
    omega
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp hpos2
  have hpos3 : 0 < ((F.erase x₁).erase x₂).card := by
    rw [Finset.card_erase_of_mem hx₂, Finset.card_erase_of_mem hx₁]
    omega
  obtain ⟨x₃, hx₃⟩ := Finset.card_pos.mp hpos3
  rw [Finset.mem_erase] at hx₂ hx₃
  rcases hx₃ with ⟨h32, hx₃'⟩
  rw [Finset.mem_erase] at hx₃'
  rcases hx₃' with ⟨h31, hx₃F⟩
  rcases hx₂ with ⟨h21, hx₂F⟩
  rcases h x₁ hx₁ x₂ hx₂F x₃ hx₃F with rfl | rfl | rfl <;> contradiction

private lemma two_circles_inter (p q : ℝ²) (hpq : p ≠ q) (r₁ r₂ : ℝ)
    (x₁ x₂ x₃ : ℝ²)
    (hx₁p : dist p x₁ = r₁) (hx₁q : dist q x₁ = r₂)
    (hx₂p : dist p x₂ = r₁) (hx₂q : dist q x₂ = r₂)
    (hx₃p : dist p x₃ = r₁) (hx₃q : dist q x₃ = r₂) :
    x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ := by
  have sq_eq (u v : ℝ²) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [Real.dist_eq]
  have e1p : (p 0 - x₁ 0) ^ 2 + (p 1 - x₁ 1) ^ 2 = r₁ ^ 2 := by
    rw [← sq_eq p x₁, hx₁p]
  have e1q : (q 0 - x₁ 0) ^ 2 + (q 1 - x₁ 1) ^ 2 = r₂ ^ 2 := by
    rw [← sq_eq q x₁, hx₁q]
  have e2p : (p 0 - x₂ 0) ^ 2 + (p 1 - x₂ 1) ^ 2 = r₁ ^ 2 := by
    rw [← sq_eq p x₂, hx₂p]
  have e2q : (q 0 - x₂ 0) ^ 2 + (q 1 - x₂ 1) ^ 2 = r₂ ^ 2 := by
    rw [← sq_eq q x₂, hx₂q]
  have e3p : (p 0 - x₃ 0) ^ 2 + (p 1 - x₃ 1) ^ 2 = r₁ ^ 2 := by
    rw [← sq_eq p x₃, hx₃p]
  have e3q : (q 0 - x₃ 0) ^ 2 + (q 1 - x₃ 1) ^ 2 = r₂ ^ 2 := by
    rw [← sq_eq q x₃, hx₃q]
  set a : ℝ := q 0 - p 0
  set b : ℝ := q 1 - p 1
  have lin12 : a * (x₂ 0 - x₁ 0) + b * (x₂ 1 - x₁ 1) = 0 := by
    dsimp [a, b]
    linear_combination (e2p - e1p - e2q + e1q) / 2
  have lin13 : a * (x₃ 0 - x₁ 0) + b * (x₃ 1 - x₁ 1) = 0 := by
    dsimp [a, b]
    linear_combination (e3p - e1p - e3q + e1q) / 2
  have lin23 : a * (x₃ 0 - x₂ 0) + b * (x₃ 1 - x₂ 1) = 0 := by
    dsimp [a, b]
    linear_combination (e3p - e2p - e3q + e2q) / 2
  have hcoord : p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
    by_contra h
    push_neg at h
    apply hpq
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases hcoord with ha0 | hb0
  · have ha : a ≠ 0 := sub_ne_zero.mpr ha0.symm
    by_cases h21 : x₂ 1 = x₁ 1
    · left
      have h20 : x₂ 0 = x₁ 0 := by
        have : a * (x₂ 0 - x₁ 0) = 0 := by
          rw [h21, sub_self, mul_zero, add_zero] at lin12
          exact lin12
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd h0 ha
        · exact sub_eq_zero.mp h0
      ext i
      fin_cases i
      · exact h20.symm
      · exact h21.symm
    · by_cases h31 : x₃ 1 = x₁ 1
      · right; left
        have h30 : x₃ 0 = x₁ 0 := by
          have : a * (x₃ 0 - x₁ 0) = 0 := by
            rw [h31, sub_self, mul_zero, add_zero] at lin13
            exact lin13
          rcases mul_eq_zero.mp this with h0 | h0
          · exact absurd h0 ha
          · exact sub_eq_zero.mp h0
        ext i
        fin_cases i
        · exact h30.symm
        · exact h31.symm
      · right; right
        have q2 : ((a ^ 2 + b ^ 2) * (x₂ 1 - x₁ 1) + 2 * a ^ 2 * (x₁ 1 - p 1) -
            2 * a * b * (x₁ 0 - p 0)) * (x₂ 1 - x₁ 1) = 0 := by
          linear_combination a ^ 2 * (e2p - e1p) +
            (b * (x₂ 1 - x₁ 1) - a * (x₂ 0 - x₁ 0) - 2 * a * (x₁ 0 - p 0)) * lin12
        have q3 : ((a ^ 2 + b ^ 2) * (x₃ 1 - x₁ 1) + 2 * a ^ 2 * (x₁ 1 - p 1) -
            2 * a * b * (x₁ 0 - p 0)) * (x₃ 1 - x₁ 1) = 0 := by
          linear_combination a ^ 2 * (e3p - e1p) +
            (b * (x₃ 1 - x₁ 1) - a * (x₃ 0 - x₁ 0) - 2 * a * (x₁ 0 - p 0)) * lin13
        have l2 : (a ^ 2 + b ^ 2) * (x₂ 1 - x₁ 1) + 2 * a ^ 2 * (x₁ 1 - p 1) -
            2 * a * b * (x₁ 0 - p 0) = 0 :=
          (mul_eq_zero.mp q2).resolve_right (sub_ne_zero.mpr h21)
        have l3 : (a ^ 2 + b ^ 2) * (x₃ 1 - x₁ 1) + 2 * a ^ 2 * (x₁ 1 - p 1) -
            2 * a * b * (x₁ 0 - p 0) = 0 :=
          (mul_eq_zero.mp q3).resolve_right (sub_ne_zero.mpr h31)
        have h32_1 : x₃ 1 = x₂ 1 := by
          have hmul : (a ^ 2 + b ^ 2) * (x₃ 1 - x₂ 1) = 0 := by linarith
          have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos))
        have h32_0 : x₃ 0 = x₂ 0 := by
          have hmul : a * (x₃ 0 - x₂ 0) = 0 := by
            rw [h32_1, sub_self, mul_zero, add_zero] at lin23
            exact lin23
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha)
        ext i
        fin_cases i
        · exact h32_0.symm
        · exact h32_1.symm
  · have hb : b ≠ 0 := sub_ne_zero.mpr hb0.symm
    by_cases h20 : x₂ 0 = x₁ 0
    · left
      have h21 : x₂ 1 = x₁ 1 := by
        have : b * (x₂ 1 - x₁ 1) = 0 := by
          rw [h20, sub_self, mul_zero, zero_add] at lin12
          exact lin12
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
      ext i
      fin_cases i
      · exact h20.symm
      · exact h21.symm
    · by_cases h30 : x₃ 0 = x₁ 0
      · right; left
        have h31 : x₃ 1 = x₁ 1 := by
          have : b * (x₃ 1 - x₁ 1) = 0 := by
            rw [h30, sub_self, mul_zero, zero_add] at lin13
            exact lin13
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
        ext i
        fin_cases i
        · exact h30.symm
        · exact h31.symm
      · right; right
        have q2 : ((a ^ 2 + b ^ 2) * (x₂ 0 - x₁ 0) + 2 * b ^ 2 * (x₁ 0 - p 0) -
            2 * a * b * (x₁ 1 - p 1)) * (x₂ 0 - x₁ 0) = 0 := by
          linear_combination b ^ 2 * (e2p - e1p) +
            (a * (x₂ 0 - x₁ 0) - b * (x₂ 1 - x₁ 1) - 2 * b * (x₁ 1 - p 1)) * lin12
        have q3 : ((a ^ 2 + b ^ 2) * (x₃ 0 - x₁ 0) + 2 * b ^ 2 * (x₁ 0 - p 0) -
            2 * a * b * (x₁ 1 - p 1)) * (x₃ 0 - x₁ 0) = 0 := by
          linear_combination b ^ 2 * (e3p - e1p) +
            (a * (x₃ 0 - x₁ 0) - b * (x₃ 1 - x₁ 1) - 2 * b * (x₁ 1 - p 1)) * lin13
        have l2 : (a ^ 2 + b ^ 2) * (x₂ 0 - x₁ 0) + 2 * b ^ 2 * (x₁ 0 - p 0) -
            2 * a * b * (x₁ 1 - p 1) = 0 :=
          (mul_eq_zero.mp q2).resolve_right (sub_ne_zero.mpr h20)
        have l3 : (a ^ 2 + b ^ 2) * (x₃ 0 - x₁ 0) + 2 * b ^ 2 * (x₁ 0 - p 0) -
            2 * a * b * (x₁ 1 - p 1) = 0 :=
          (mul_eq_zero.mp q3).resolve_right (sub_ne_zero.mpr h30)
        have h32_0 : x₃ 0 = x₂ 0 := by
          have hmul : (a ^ 2 + b ^ 2) * (x₃ 0 - x₂ 0) = 0 := by linarith
          have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos))
        have h32_1 : x₃ 1 = x₂ 1 := by
          have hmul : b * (x₃ 1 - x₂ 1) = 0 := by
            rw [h32_0, sub_self, mul_zero, zero_add] at lin23
            exact lin23
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb)
        ext i
        fin_cases i
        · exact h32_0.symm
        · exact h32_1.symm

theorem solution : type_of% @Erdos652.erdos_652.variants.product := by
  refine ⟨1 / 4, by norm_num, fun points p hp q hq hpq => ?_⟩
  dsimp [distinctDistancesFrom]
  set S : Finset ℝ² := (points.erase p).erase q
  set Dp : Finset ℝ := (points.erase p).image (fun x => dist x p)
  set Dq : Finset ℝ := (points.erase q).image (fun x => dist x q)
  have hqp : q ∈ points.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hpq' : p ∈ points.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
  have hDp_pos : 1 ≤ Dp.card := by
    rw [Finset.one_le_card]
    exact ⟨dist q p, Finset.mem_image_of_mem _ hqp⟩
  have hDq_pos : 1 ≤ Dq.card := by
    rw [Finset.one_le_card]
    exact ⟨dist p q, Finset.mem_image_of_mem _ hpq'⟩
  have hcard_S : points.card = S.card + 2 := by
    have h1 : S.card = (points.erase p).card - 1 := Finset.card_erase_of_mem hqp
    have h2 : (points.erase p).card = points.card - 1 := Finset.card_erase_of_mem hp
    have h3 : 1 ≤ (points.erase p).card := Finset.one_le_card.mpr ⟨q, hqp⟩
    have h4 : 1 ≤ points.card := Finset.one_le_card.mpr ⟨p, hp⟩
    omega
  let f : ℝ² → ℝ × ℝ := fun x => (dist x p, dist x q)
  have hf_maps : ∀ x ∈ S, f x ∈ Dp ×ˢ Dq := by
    intro x hx
    rw [Finset.mem_erase] at hx
    rcases hx with ⟨hxq, hxp'⟩
    have hxp'' : x ∈ points.erase p := hxp'
    rw [Finset.mem_erase] at hxp'
    have hxq' : x ∈ points.erase q := Finset.mem_erase.mpr ⟨hxq, hxp'.2⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hxp'', Finset.mem_image_of_mem _ hxq'⟩
  have hfiber : ∀ y ∈ Dp ×ˢ Dq, (S.filter (fun x => f x = y)).card ≤ 2 := by
    intro y _
    apply card_le_two
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃
    rw [Finset.mem_filter] at hx₁ hx₂ hx₃
    have hx₁' : dist x₁ p = y.1 ∧ dist x₁ q = y.2 := Prod.ext_iff.mp hx₁.2
    have hx₂' : dist x₂ p = y.1 ∧ dist x₂ q = y.2 := Prod.ext_iff.mp hx₂.2
    have hx₃' : dist x₃ p = y.1 ∧ dist x₃ q = y.2 := Prod.ext_iff.mp hx₃.2
    exact two_circles_inter p q hpq y.1 y.2 x₁ x₂ x₃
      (by rw [dist_comm]; exact hx₁'.1) (by rw [dist_comm]; exact hx₁'.2)
      (by rw [dist_comm]; exact hx₂'.1) (by rw [dist_comm]; exact hx₂'.2)
      (by rw [dist_comm]; exact hx₃'.1) (by rw [dist_comm]; exact hx₃'.2)
  have hS_bound : S.card ≤ 2 * (Dp.card * Dq.card) := by
    have hsum : S.card = ∑ y ∈ Dp ×ˢ Dq, (S.filter (fun x => f x = y)).card :=
      Finset.card_eq_sum_card_fiberwise hf_maps
    have hle : ∑ y ∈ Dp ×ˢ Dq, (S.filter (fun x => f x = y)).card ≤ (Dp ×ˢ Dq).card • 2 :=
      Finset.sum_le_card_nsmul _ _ 2 hfiber
    rw [smul_eq_mul, Finset.card_product] at hle
    omega
  have hprod_pos : 1 ≤ Dp.card * Dq.card := Nat.mul_pos hDp_pos hDq_pos
  have hpts_bound : points.card ≤ 4 * (Dp.card * Dq.card) := by omega
  have hreal : (1 / 4 : ℝ) * points.card ≤ (Dp.card : ℝ) * Dq.card := by
    have h1 : (points.card : ℝ) ≤ 4 * ((Dp.card : ℝ) * Dq.card) := by
      exact_mod_cast hpts_bound
    linarith
  refine le_trans hreal (mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · exact Nat.cast_le.mpr (le_of_eq (by congr 1; ext y; simp [Dp]))
  · exact Nat.cast_le.mpr (le_of_eq (by congr 1; ext y; simp [Dq]))

end Submission
