import FormalConjectures.ErdosProblems.«1129»
namespace Submission

open Erdos1129

private lemma lebesgueFunction_three (y : Fin 3 → ℝ) (t : ℝ) :
    lebesgueFunction y t =
      |(t - y 1) / (y 0 - y 1) * ((t - y 2) / (y 0 - y 2))| +
      |(t - y 0) / (y 1 - y 0) * ((t - y 2) / (y 1 - y 2))| +
      |(t - y 0) / (y 2 - y 0) * ((t - y 1) / (y 2 - y 1))| := by
  rw [lebesgueFunction_eq, Fin.sum_univ_three]
  have e0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have e1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have e2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [e0, e1, e2]
  rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]

private lemma lebesgueFunction_three_left {y : Fin 3 → ℝ} (hy : StrictMono y) {t : ℝ}
    (ht0 : y 0 ≤ t) (ht1 : t ≤ y 1) :
    lebesgueFunction y t = 1 + 2 * (t - y 0) * (y 1 - t) / ((y 2 - y 0) * (y 2 - y 1)) := by
  have h01 : y 0 < y 1 := hy (by decide)
  have h12 : y 1 < y 2 := hy (by decide)
  have h02 : y 0 < y 2 := hy (by decide)
  rw [lebesgueFunction_three]
  have a0 : 0 ≤ (t - y 1) / (y 0 - y 1) * ((t - y 2) / (y 0 - y 2)) :=
    mul_nonneg (div_nonneg_of_nonpos (sub_nonpos.mpr ht1) (sub_nonpos.mpr h01.le))
      (div_nonneg_of_nonpos (sub_nonpos.mpr (ht1.trans h12.le)) (sub_nonpos.mpr h02.le))
  have a1 : 0 ≤ (t - y 0) / (y 1 - y 0) * ((t - y 2) / (y 1 - y 2)) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr ht0) (sub_nonneg.mpr h01.le))
      (div_nonneg_of_nonpos (sub_nonpos.mpr (ht1.trans h12.le)) (sub_nonpos.mpr h12.le))
  have a2 : (t - y 0) / (y 2 - y 0) * ((t - y 1) / (y 2 - y 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (sub_nonneg.mpr ht0) (sub_nonneg.mpr h02.le))
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht1) (sub_nonneg.mpr h12.le))
  rw [abs_of_nonneg a0, abs_of_nonneg a1, abs_of_nonpos a2]
  have d01 : y 0 - y 1 ≠ 0 := by linarith
  have d10 : y 1 - y 0 ≠ 0 := by linarith
  have d02 : y 0 - y 2 ≠ 0 := by linarith
  have d20 : y 2 - y 0 ≠ 0 := by linarith
  have d12 : y 1 - y 2 ≠ 0 := by linarith
  have d21 : y 2 - y 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma lebesgueFunction_three_right {y : Fin 3 → ℝ} (hy : StrictMono y) {t : ℝ}
    (ht1 : y 1 ≤ t) (ht2 : t ≤ y 2) :
    lebesgueFunction y t = 1 + 2 * (t - y 1) * (y 2 - t) / ((y 1 - y 0) * (y 2 - y 0)) := by
  have h01 : y 0 < y 1 := hy (by decide)
  have h12 : y 1 < y 2 := hy (by decide)
  have h02 : y 0 < y 2 := hy (by decide)
  rw [lebesgueFunction_three]
  have a0 : (t - y 1) / (y 0 - y 1) * ((t - y 2) / (y 0 - y 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (sub_nonpos.mpr h01.le))
      (div_nonneg_of_nonpos (sub_nonpos.mpr ht2) (sub_nonpos.mpr h02.le))
  have a1 : 0 ≤ (t - y 0) / (y 1 - y 0) * ((t - y 2) / (y 1 - y 2)) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (h01.le.trans ht1)) (sub_nonneg.mpr h01.le))
      (div_nonneg_of_nonpos (sub_nonpos.mpr ht2) (sub_nonpos.mpr h12.le))
  have a2 : 0 ≤ (t - y 0) / (y 2 - y 0) * ((t - y 1) / (y 2 - y 1)) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (h01.le.trans ht1)) (sub_nonneg.mpr h02.le))
      (div_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h12.le))
  rw [abs_of_nonpos a0, abs_of_nonneg a1, abs_of_nonneg a2]
  have d01 : y 0 - y 1 ≠ 0 := by linarith
  have d10 : y 1 - y 0 ≠ 0 := by linarith
  have d02 : y 0 - y 2 ≠ 0 := by linarith
  have d20 : y 2 - y 0 ≠ 0 := by linarith
  have d12 : y 1 - y 2 ≠ 0 := by linarith
  have d21 : y 2 - y 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma bddAbove_lebesgueFunction {y : Fin 3 → ℝ} (hy : IsNodeSet y) :
    BddAbove (Set.image (lebesgueFunction y) (Set.Icc (-1 : ℝ) 1)) := by
  refine ⟨2 / |y 0 - y 1| * (2 / |y 0 - y 2|) +
      2 / |y 1 - y 0| * (2 / |y 1 - y 2|) +
      2 / |y 2 - y 0| * (2 / |y 2 - y 1|), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [lebesgueFunction_three]
  have hb : ∀ i : Fin 3, |t - y i| ≤ 2 := fun i => by
    have hi := hy.2 i
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hi.1, hi.2]
  have bd : ∀ a b c d : ℝ, |a| ≤ 2 → |b| ≤ 2 →
      |a / c * (b / d)| ≤ 2 / |c| * (2 / |d|) := fun a b c d ha hb => by
    rw [abs_mul, abs_div, abs_div]
    exact mul_le_mul (div_le_div_of_nonneg_right ha (abs_nonneg c))
      (div_le_div_of_nonneg_right hb (abs_nonneg d)) (by positivity) (by positivity)
  linarith [bd _ _ (y 0 - y 1) (y 0 - y 2) (hb 1) (hb 2),
    bd _ _ (y 1 - y 0) (y 1 - y 2) (hb 0) (hb 2),
    bd _ _ (y 2 - y 0) (y 2 - y 1) (hb 0) (hb 1)]

private lemma lebesgueFunction_midpoint_left {y : Fin 3 → ℝ} (hy : StrictMono y) :
    lebesgueFunction y ((y 0 + y 1) / 2) - 5 / 4 =
      ((y 1 - y 0) - (y 2 - y 1)) * (2 * (y 1 - y 0) + (y 2 - y 1)) /
        (4 * (y 2 - y 0) * (y 2 - y 1)) := by
  have h01 : y 0 < y 1 := hy (by decide)
  have h12 : y 1 < y 2 := hy (by decide)
  have h02 : y 0 < y 2 := hy (by decide)
  rw [lebesgueFunction_three_left hy (by linarith) (by linarith)]
  have d20 : y 2 - y 0 ≠ 0 := by linarith
  have d21 : y 2 - y 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma lebesgueFunction_midpoint_right {y : Fin 3 → ℝ} (hy : StrictMono y) :
    lebesgueFunction y ((y 1 + y 2) / 2) - 5 / 4 =
      ((y 2 - y 1) - (y 1 - y 0)) * (2 * (y 2 - y 1) + (y 1 - y 0)) /
        (4 * (y 1 - y 0) * (y 2 - y 0)) := by
  have h01 : y 0 < y 1 := hy (by decide)
  have h12 : y 1 < y 2 := hy (by decide)
  have h02 : y 0 < y 2 := hy (by decide)
  rw [lebesgueFunction_three_right hy (by linarith) (by linarith)]
  have d10 : y 1 - y 0 ≠ 0 := by linarith
  have d20 : y 2 - y 0 ≠ 0 := by linarith
  field_simp
  ring

private lemma lebesgueConstant_three_ge {y : Fin 3 → ℝ} (hy : IsNodeSet y) :
    5 / 4 ≤ lebesgueConstant y := by
  have h01 : y 0 < y 1 := hy.1 (by decide)
  have h12 : y 1 < y 2 := hy.1 (by decide)
  have h02 : y 0 < y 2 := hy.1 (by decide)
  have hb := bddAbove_lebesgueFunction hy
  have ht1 : (y 0 + y 1) / 2 ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [(hy.2 0).1, (hy.2 1).1], by linarith [(hy.2 0).2, (hy.2 1).2]⟩
  have ht2 : (y 1 + y 2) / 2 ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [(hy.2 1).1, (hy.2 2).1], by linarith [(hy.2 1).2, (hy.2 2).2]⟩
  rcases le_total (y 2 - y 1) (y 1 - y 0) with h | h
  · have hge : 0 ≤ lebesgueFunction y ((y 0 + y 1) / 2) - 5 / 4 := by
      rw [lebesgueFunction_midpoint_left hy.1]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    exact (by linarith : 5 / 4 ≤ lebesgueFunction y ((y 0 + y 1) / 2)).trans
      (le_csSup hb ⟨_, ht1, rfl⟩)
  · have hge : 0 ≤ lebesgueFunction y ((y 1 + y 2) / 2) - 5 / 4 := by
      rw [lebesgueFunction_midpoint_right hy.1]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    exact (by linarith : 5 / 4 ≤ lebesgueFunction y ((y 1 + y 2) / 2)).trans
      (le_csSup hb ⟨_, ht2, rfl⟩)

private lemma x0_isNodeSet : IsNodeSet (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  · intro i
    fin_cases i <;> simp

private lemma x0_isCanonical : IsCanonical (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) :=
  ⟨x0_isNodeSet, ⟨0, rfl⟩, ⟨2, rfl⟩⟩

private lemma x0_lebesgueConstant :
    lebesgueConstant (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) = 5 / 4 := by
  have hx0 : (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) 0 = -1 := rfl
  have hx1 : (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) 1 = 0 := rfl
  have hx2 : (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  have hle : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      lebesgueFunction (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) t ≤ 5 / 4 := by
    intro t ht
    rcases le_total t 0 with ht0 | ht0
    · rw [lebesgueFunction_three_left x0_isNodeSet.1 (by linarith [ht.1]) (by linarith)]
      rw [hx0, hx1, hx2]
      nlinarith [sq_nonneg (t + 1 / 2)]
    · rw [lebesgueFunction_three_right x0_isNodeSet.1 (by linarith) (by linarith [ht.2])]
      rw [hx0, hx1, hx2]
      nlinarith [sq_nonneg (t - 1 / 2)]
  have hhalf : lebesgueFunction (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) (1 / 2) = 5 / 4 := by
    rw [lebesgueFunction_three_right x0_isNodeSet.1 (by linarith) (by linarith)]
    rw [hx0, hx1, hx2]
    norm_num
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hle t ht
  · refine le_csSup ?_ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hhalf⟩
    refine ⟨5 / 4, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hle t ht

theorem solution : type_of% @Erdos1129.erdos_1129.variants.three_nodes := by
  refine ⟨?_, x0_lebesgueConstant⟩
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hcan, hmin⟩
    have hx0 : x 0 = -1 := by
      rcases hcan.2.1 with ⟨i, hi⟩
      fin_cases i
      · exact hi
      · change x 1 = -1 at hi
        have := hcan.1.1 (by decide : (0 : Fin 3) < 1)
        linarith [(hcan.1.2 0).1]
      · change x 2 = -1 at hi
        have := hcan.1.1 (by decide : (0 : Fin 3) < 2)
        linarith [(hcan.1.2 0).1]
    have hx2 : x 2 = 1 := by
      rcases hcan.2.2 with ⟨i, hi⟩
      fin_cases i
      · change x 0 = 1 at hi
        have := hcan.1.1 (by decide : (0 : Fin 3) < 2)
        linarith [(hcan.1.2 2).2]
      · change x 1 = 1 at hi
        have := hcan.1.1 (by decide : (1 : Fin 3) < 2)
        linarith [(hcan.1.2 2).2]
      · exact hi
    have hlc : lebesgueConstant x ≤ 5 / 4 := by
      have := hmin.2 ![(-1 : ℝ), 0, 1] x0_isNodeSet
      linarith [x0_lebesgueConstant]
    have hb := bddAbove_lebesgueFunction hcan.1
    have h01 : x 0 < x 1 := hcan.1.1 (by decide)
    have h12 : x 1 < x 2 := hcan.1.1 (by decide)
    have h02 : x 0 < x 2 := hcan.1.1 (by decide)
    have ht1 : (x 0 + x 1) / 2 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [(hcan.1.2 0).1, (hcan.1.2 1).1], by linarith [(hcan.1.2 0).2, (hcan.1.2 1).2]⟩
    have ht2 : (x 1 + x 2) / 2 ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [(hcan.1.2 1).1, (hcan.1.2 2).1], by linarith [(hcan.1.2 1).2, (hcan.1.2 2).2]⟩
    have hm1 : lebesgueFunction x ((x 0 + x 1) / 2) ≤ 5 / 4 :=
      (le_csSup hb ⟨_, ht1, rfl⟩).trans hlc
    have hm2 : lebesgueFunction x ((x 1 + x 2) / 2) ≤ 5 / 4 :=
      (le_csSup hb ⟨_, ht2, rfl⟩).trans hlc
    have hnot1 : ¬ (x 2 - x 1 < x 1 - x 0) := by
      intro hlt
      have hpos : 0 < lebesgueFunction x ((x 0 + x 1) / 2) - 5 / 4 := by
        rw [lebesgueFunction_midpoint_left hcan.1.1]
        exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
      linarith
    have hnot2 : ¬ (x 1 - x 0 < x 2 - x 1) := by
      intro hlt
      have hpos : 0 < lebesgueFunction x ((x 1 + x 2) / 2) - 5 / 4 := by
        rw [lebesgueFunction_midpoint_right hcan.1.1]
        exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
      linarith
    have hx1 : x 1 = 0 := by linarith
    ext i
    fin_cases i
    · change x 0 = -1; exact hx0
    · change x 1 = 0; exact hx1
    · change x 2 = 1; exact hx2
  · rintro rfl
    refine ⟨x0_isCanonical, x0_isNodeSet, fun y hy => ?_⟩
    rw [x0_lebesgueConstant]
    exact lebesgueConstant_three_ge hy

end Submission
