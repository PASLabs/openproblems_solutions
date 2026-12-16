import FormalConjectures.ErdosProblems.«1129»
namespace Submission

open Erdos1129

private lemma prod_triple_real {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin 4 → ℝ) :
    ∏ i ∈ ({a, b, c} : Finset (Fin 4)), f i = f a * f b * f c := by
  rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
  ring

private lemma lebesgueFunction_four (y : Fin 4 → ℝ) (t : ℝ) :
    lebesgueFunction y t =
      |(t - y 1) / (y 0 - y 1) * ((t - y 2) / (y 0 - y 2)) * ((t - y 3) / (y 0 - y 3))| +
      |(t - y 0) / (y 1 - y 0) * ((t - y 2) / (y 1 - y 2)) * ((t - y 3) / (y 1 - y 3))| +
      |(t - y 0) / (y 2 - y 0) * ((t - y 1) / (y 2 - y 1)) * ((t - y 3) / (y 2 - y 3))| +
      |(t - y 0) / (y 3 - y 0) * ((t - y 1) / (y 3 - y 1)) * ((t - y 2) / (y 3 - y 2))| := by
  rw [lebesgueFunction_eq, Fin.sum_univ_four]
  have e0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have e1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have e2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  have e3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  rw [e0, e1, e2, e3]
  rw [prod_triple_real (by decide) (by decide) (by decide),
      prod_triple_real (by decide) (by decide) (by decide),
      prod_triple_real (by decide) (by decide) (by decide),
      prod_triple_real (by decide) (by decide) (by decide)]

private lemma lebesgueFunction_four_left {y : Fin 4 → ℝ} (hy : StrictMono y) {s : ℝ}
    (hs0 : y 0 ≤ s) (hs1 : s ≤ y 1) :
    lebesgueFunction y s =
      1 + 2 * (s - y 0) * (y 1 - s) * (y 3 - s) /
        ((y 2 - y 0) * (y 2 - y 1) * (y 3 - y 2)) := by
  have h01 : y 0 < y 1 := hy (by decide)
  have h12 : y 1 < y 2 := hy (by decide)
  have h23 : y 2 < y 3 := hy (by decide)
  have h02 : y 0 < y 2 := hy (by decide)
  have h03 : y 0 < y 3 := hy (by decide)
  have h13 : y 1 < y 3 := hy (by decide)
  rw [lebesgueFunction_four]
  have a0 : 0 ≤ (s - y 1) / (y 0 - y 1) * ((s - y 2) / (y 0 - y 2)) * ((s - y 3) / (y 0 - y 3)) :=
    mul_nonneg (mul_nonneg
      (div_nonneg_of_nonpos (sub_nonpos.mpr hs1) (sub_nonpos.mpr h01.le))
      (div_nonneg_of_nonpos (sub_nonpos.mpr (hs1.trans h12.le)) (sub_nonpos.mpr h02.le)))
      (div_nonneg_of_nonpos (sub_nonpos.mpr (hs1.trans h13.le)) (sub_nonpos.mpr h03.le))
  have a1 : 0 ≤ (s - y 0) / (y 1 - y 0) * ((s - y 2) / (y 1 - y 2)) * ((s - y 3) / (y 1 - y 3)) :=
    mul_nonneg (mul_nonneg
      (div_nonneg (sub_nonneg.mpr hs0) (sub_nonneg.mpr h01.le))
      (div_nonneg_of_nonpos (sub_nonpos.mpr (hs1.trans h12.le)) (sub_nonpos.mpr h12.le)))
      (div_nonneg_of_nonpos (sub_nonpos.mpr (hs1.trans h13.le)) (sub_nonpos.mpr h13.le))
  have a2 : (s - y 0) / (y 2 - y 0) * ((s - y 1) / (y 2 - y 1)) * ((s - y 3) / (y 2 - y 3)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (sub_nonneg.mpr hs0) (sub_nonneg.mpr h02.le))
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs1) (sub_nonneg.mpr h12.le)))
      (div_nonneg_of_nonpos (sub_nonpos.mpr (hs1.trans h13.le)) (sub_nonpos.mpr h23.le))
  have a3 : 0 ≤ (s - y 0) / (y 3 - y 0) * ((s - y 1) / (y 3 - y 1)) * ((s - y 2) / (y 3 - y 2)) :=
    mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (sub_nonneg.mpr hs0) (sub_nonneg.mpr h03.le))
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs1) (sub_nonneg.mpr h13.le)))
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hs1.trans h12.le)) (sub_nonneg.mpr h23.le))
  rw [abs_of_nonneg a0, abs_of_nonneg a1, abs_of_nonpos a2, abs_of_nonneg a3]
  have d01 : y 0 - y 1 ≠ 0 := by linarith
  have d10 : y 1 - y 0 ≠ 0 := by linarith
  have d02 : y 0 - y 2 ≠ 0 := by linarith
  have d20 : y 2 - y 0 ≠ 0 := by linarith
  have d03 : y 0 - y 3 ≠ 0 := by linarith
  have d30 : y 3 - y 0 ≠ 0 := by linarith
  have d12 : y 1 - y 2 ≠ 0 := by linarith
  have d21 : y 2 - y 1 ≠ 0 := by linarith
  have d13 : y 1 - y 3 ≠ 0 := by linarith
  have d31 : y 3 - y 1 ≠ 0 := by linarith
  have d23 : y 2 - y 3 ≠ 0 := by linarith
  have d32 : y 3 - y 2 ≠ 0 := by linarith
  field_simp
  ring

private lemma lebesgueFunction_four_right {y : Fin 4 → ℝ} (hy : StrictMono y) {s : ℝ}
    (hs2 : y 2 ≤ s) (hs3 : s ≤ y 3) :
    lebesgueFunction y s =
      1 + 2 * (s - y 0) * (s - y 2) * (y 3 - s) /
        ((y 1 - y 0) * (y 2 - y 1) * (y 3 - y 1)) := by
  have h01 : y 0 < y 1 := hy (by decide)
  have h12 : y 1 < y 2 := hy (by decide)
  have h23 : y 2 < y 3 := hy (by decide)
  have h02 : y 0 < y 2 := hy (by decide)
  have h03 : y 0 < y 3 := hy (by decide)
  have h13 : y 1 < y 3 := hy (by decide)
  rw [lebesgueFunction_four]
  have a0 : 0 ≤ (s - y 1) / (y 0 - y 1) * ((s - y 2) / (y 0 - y 2)) * ((s - y 3) / (y 0 - y 3)) :=
    mul_nonneg
      (mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h12.le.trans hs2)) (sub_nonpos.mpr h01.le))
        (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs2) (sub_nonpos.mpr h02.le)))
      (div_nonneg_of_nonpos (sub_nonpos.mpr hs3) (sub_nonpos.mpr h03.le))
  have a1 : (s - y 0) / (y 1 - y 0) * ((s - y 2) / (y 1 - y 2)) * ((s - y 3) / (y 1 - y 3)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (sub_nonneg.mpr (h02.le.trans hs2)) (sub_nonneg.mpr h01.le))
        (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs2) (sub_nonpos.mpr h12.le)))
      (div_nonneg_of_nonpos (sub_nonpos.mpr hs3) (sub_nonpos.mpr h13.le))
  have a2 : 0 ≤ (s - y 0) / (y 2 - y 0) * ((s - y 1) / (y 2 - y 1)) * ((s - y 3) / (y 2 - y 3)) :=
    mul_nonneg (mul_nonneg
      (div_nonneg (sub_nonneg.mpr (h02.le.trans hs2)) (sub_nonneg.mpr h02.le))
      (div_nonneg (sub_nonneg.mpr (h12.le.trans hs2)) (sub_nonneg.mpr h12.le)))
      (div_nonneg_of_nonpos (sub_nonpos.mpr hs3) (sub_nonpos.mpr h23.le))
  have a3 : 0 ≤ (s - y 0) / (y 3 - y 0) * ((s - y 1) / (y 3 - y 1)) * ((s - y 2) / (y 3 - y 2)) :=
    mul_nonneg (mul_nonneg
      (div_nonneg (sub_nonneg.mpr (h02.le.trans hs2)) (sub_nonneg.mpr h03.le))
      (div_nonneg (sub_nonneg.mpr (h12.le.trans hs2)) (sub_nonneg.mpr h13.le)))
      (div_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr h23.le))
  rw [abs_of_nonneg a0, abs_of_nonpos a1, abs_of_nonneg a2, abs_of_nonneg a3]
  have d01 : y 0 - y 1 ≠ 0 := by linarith
  have d10 : y 1 - y 0 ≠ 0 := by linarith
  have d02 : y 0 - y 2 ≠ 0 := by linarith
  have d20 : y 2 - y 0 ≠ 0 := by linarith
  have d03 : y 0 - y 3 ≠ 0 := by linarith
  have d30 : y 3 - y 0 ≠ 0 := by linarith
  have d12 : y 1 - y 2 ≠ 0 := by linarith
  have d21 : y 2 - y 1 ≠ 0 := by linarith
  have d13 : y 1 - y 3 ≠ 0 := by linarith
  have d31 : y 3 - y 1 ≠ 0 := by linarith
  have d23 : y 2 - y 3 ≠ 0 := by linarith
  have d32 : y 3 - y 2 ≠ 0 := by linarith
  field_simp
  ring

private lemma lebesgueFunction_four_mid {a b s : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1)
    (hsa : a ≤ s) (hsb : s ≤ b) :
    lebesgueFunction (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) s =
      1 + 2 * (s - a) * (b - s) * (1 + a * b + (a + b) * s) / ((1 - a ^ 2) * (1 - b ^ 2)) := by
  have h0 : (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) 0 = -1 := rfl
  have h1 : (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) 1 = a := rfl
  have h2 : (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) 2 = b := rfl
  have h3 : (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) 3 = 1 := rfl
  rw [lebesgueFunction_four, h0, h1, h2, h3]
  have a0 : (s - a) / (-1 - a) * ((s - b) / (-1 - b)) * ((s - 1) / (-1 - 1)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsa) (by linarith))
        (div_nonneg_of_nonpos (sub_nonpos.mpr hsb) (by linarith)))
      (div_nonneg_of_nonpos (by linarith [hsb.trans hb.le]) (by norm_num))
  have a1 : 0 ≤ (s - -1) / (a - -1) * ((s - b) / (a - b)) * ((s - 1) / (a - 1)) :=
    mul_nonneg (mul_nonneg
      (div_nonneg (by linarith [ha.le.trans hsa]) (by linarith))
      (div_nonneg_of_nonpos (sub_nonpos.mpr hsb) (by linarith)))
      (div_nonneg_of_nonpos (by linarith [hsb.trans hb.le]) (by linarith))
  have a2 : 0 ≤ (s - -1) / (b - -1) * ((s - a) / (b - a)) * ((s - 1) / (b - 1)) :=
    mul_nonneg (mul_nonneg
      (div_nonneg (by linarith [ha.le.trans hsa]) (by linarith))
      (div_nonneg (sub_nonneg.mpr hsa) (by linarith)))
      (div_nonneg_of_nonpos (by linarith [hsb.trans hb.le]) (by linarith))
  have a3 : (s - -1) / (1 - -1) * ((s - a) / (1 - a)) * ((s - b) / (1 - b)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg
        (div_nonneg (by linarith [ha.le.trans hsa]) (by norm_num))
        (div_nonneg (sub_nonneg.mpr hsa) (by linarith)))
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsb) (by linarith))
  rw [abs_of_nonpos a0, abs_of_nonneg a1, abs_of_nonneg a2, abs_of_nonpos a3]
  have d01 : -1 - a ≠ 0 := by linarith
  have d10 : a - -1 ≠ 0 := by linarith
  have d02 : -1 - b ≠ 0 := by linarith
  have d20 : b - -1 ≠ 0 := by linarith
  have dab : a - b ≠ 0 := by linarith
  have dba : b - a ≠ 0 := by linarith
  have da1 : a - 1 ≠ 0 := by linarith
  have d1a : 1 - a ≠ 0 := by linarith
  have db1 : b - 1 ≠ 0 := by linarith
  have d1b : 1 - b ≠ 0 := by linarith
  have d1a2 : 1 - a ^ 2 ≠ 0 := by nlinarith
  have d1b2 : 1 - b ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

private lemma bddAbove_lebesgueFunction_four {y : Fin 4 → ℝ} (hy : IsNodeSet y) :
    BddAbove (Set.image (lebesgueFunction y) (Set.Icc (-1 : ℝ) 1)) := by
  refine ⟨2 / |y 0 - y 1| * (2 / |y 0 - y 2|) * (2 / |y 0 - y 3|) +
      2 / |y 1 - y 0| * (2 / |y 1 - y 2|) * (2 / |y 1 - y 3|) +
      2 / |y 2 - y 0| * (2 / |y 2 - y 1|) * (2 / |y 2 - y 3|) +
      2 / |y 3 - y 0| * (2 / |y 3 - y 1|) * (2 / |y 3 - y 2|), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [lebesgueFunction_four]
  have hb : ∀ i : Fin 4, |t - y i| ≤ 2 := fun i => by
    have hi := hy.2 i
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hi.1, hi.2]
  have bd : ∀ a b c d e f : ℝ, |a| ≤ 2 → |b| ≤ 2 → |c| ≤ 2 →
      |a / d * (b / e) * (c / f)| ≤ 2 / |d| * (2 / |e|) * (2 / |f|) :=
    fun a b c d e f ha hb hc => by
      rw [abs_mul, abs_mul, abs_div, abs_div, abs_div]
      refine mul_le_mul (mul_le_mul
        (div_le_div_of_nonneg_right ha (abs_nonneg d))
        (div_le_div_of_nonneg_right hb (abs_nonneg e)) (by positivity) (by positivity))
        (div_le_div_of_nonneg_right hc (abs_nonneg f)) (by positivity) (by positivity)
  linarith [bd _ _ _ (y 0 - y 1) (y 0 - y 2) (y 0 - y 3) (hb 1) (hb 2) (hb 3),
    bd _ _ _ (y 1 - y 0) (y 1 - y 2) (y 1 - y 3) (hb 0) (hb 2) (hb 3),
    bd _ _ _ (y 2 - y 0) (y 2 - y 1) (y 2 - y 3) (hb 0) (hb 1) (hb 3),
    bd _ _ _ (y 3 - y 0) (y 3 - y 1) (y 3 - y 2) (hb 0) (hb 1) (hb 2)]

private lemma canonical_four_isNodeSet {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1) :
    IsNodeSet (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · intro i
    fin_cases i <;> simp [Set.mem_Icc]
    · constructor <;> linarith
    · constructor <;> linarith

private lemma affine_rescale_le {y : Fin 4 → ℝ} (hy : IsNodeSet y) :
    ∃ a b : ℝ, -1 < a ∧ a < b ∧ b < 1 ∧
      lebesgueConstant (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) ≤ lebesgueConstant y := by
  have h01 : y 0 < y 1 := hy.1 (by decide)
  have h12 : y 1 < y 2 := hy.1 (by decide)
  have h23 : y 2 < y 3 := hy.1 (by decide)
  have h03 : y 0 < y 3 := hy.1 (by decide)
  let m := (y 0 + y 3) / 2
  let d := (y 3 - y 0) / 2
  have hd : 0 < d := by dsimp only [d]; linarith
  let a := (y 1 - m) / d
  let b := (y 2 - m) / d
  have ha : -1 < a := by
    dsimp only [a]
    rw [lt_div_iff₀ hd]
    dsimp only [m, d]
    linarith
  have hab : a < b := by
    dsimp only [a, b]
    exact div_lt_div_of_pos_right (by linarith) hd
  have hb : b < 1 := by
    dsimp only [b]
    rw [div_lt_iff₀ hd]
    dsimp only [m, d]
    linarith
  refine ⟨a, b, ha, hab, hb, ?_⟩
  let z : Fin 4 → ℝ := ![(-1 : ℝ), a, b, 1]
  have hz_strict : StrictMono z := (canonical_four_isNodeSet ha hab hb).1
  have hz_eq : ∀ i : Fin 4, z i = (y i - m) / d := by
    intro i
    fin_cases i
    · change (-1 : ℝ) = (y 0 - m) / d
      dsimp only [m, d]
      rw [eq_comm, div_eq_iff (by linarith)]
      ring
    · change a = (y 1 - m) / d; rfl
    · change b = (y 2 - m) / d; rfl
    · change (1 : ℝ) = (y 3 - m) / d
      dsimp only [m, d]
      rw [eq_comm, div_eq_iff (by linarith)]
      ring
  have hby := bddAbove_lebesgueFunction_four hy
  apply csSup_le
  · exact ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hu : m + s * d ∈ Set.Icc (-1 : ℝ) 1 := by
      have h0 := (hy.2 0).1
      have h3 := (hy.2 3).2
      dsimp only [m, d]
      constructor
      · nlinarith [hs.1]
      · nlinarith [hs.2]
    have hfun : lebesgueFunction z s = lebesgueFunction y (m + s * d) := by
      rw [lebesgueFunction_eq, lebesgueFunction_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hi).1.symm
      have hyki : y k - y i ≠ 0 := sub_ne_zero.mpr (hy.1.injective.ne hki)
      rw [hz_eq k, hz_eq i]
      have hd0 : d ≠ 0 := hd.ne'
      have h1 : s - (y i - m) / d = (m + s * d - y i) / d := by
        rw [eq_div_iff hd0, sub_mul, div_mul_cancel₀ _ hd0]
        ring
      have h2 : (y k - m) / d - (y i - m) / d = (y k - y i) / d := by
        rw [← sub_div]
        ring
      rw [h1, h2, div_eq_div_iff (div_ne_zero hyki hd0) hyki]
      ring
    rw [hfun]
    exact le_csSup hby ⟨_, hu, rfl⟩

private lemma t_sq_lt_one_fifth {t : ℝ} (hroot : 25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1 = 0) :
    t ^ 2 < 1 / 5 := by
  by_contra h
  push_neg at h
  have h4 : (1 / 5 : ℝ) ^ 2 ≤ t ^ 4 := by nlinarith
  have h6 : (1 / 5 : ℝ) ^ 3 ≤ t ^ 6 := by nlinarith [sq_nonneg t]
  linarith

private lemma cubic_identity (t s : ℝ) :
    s ^ 3 - t * s ^ 2 - s + t + 2 * t ^ 3 -
      (s - t * (4 + 9 * t ^ 2) / (3 + t ^ 2)) ^ 2 *
        (s - (-t * (5 + 17 * t ^ 2) / (3 + t ^ 2))) =
    (25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1) *
      (9 * s * (3 + t ^ 2) - t * (55 * t ^ 2 + 27)) / (3 + t ^ 2) ^ 3 := by
  have hd : 3 + t ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff (pow_ne_zero 3 hd)]
  have h1 : (s - t * (4 + 9 * t ^ 2) / (3 + t ^ 2)) * (3 + t ^ 2) =
      s * (3 + t ^ 2) - t * (4 + 9 * t ^ 2) := by
    rw [sub_mul, div_mul_cancel₀ _ hd]
  have h2 : (s - (-t * (5 + 17 * t ^ 2) / (3 + t ^ 2))) * (3 + t ^ 2) =
      s * (3 + t ^ 2) + t * (5 + 17 * t ^ 2) := by
    rw [sub_mul, div_mul_cancel₀ _ hd]
    ring
  calc
    (s ^ 3 - t * s ^ 2 - s + t + 2 * t ^ 3 -
        (s - t * (4 + 9 * t ^ 2) / (3 + t ^ 2)) ^ 2 *
          (s - -t * (5 + 17 * t ^ 2) / (3 + t ^ 2))) *
      (3 + t ^ 2) ^ 3
      = (s ^ 3 - t * s ^ 2 - s + t + 2 * t ^ 3) * (3 + t ^ 2) ^ 3 -
          ((s - t * (4 + 9 * t ^ 2) / (3 + t ^ 2)) * (3 + t ^ 2)) ^ 2 *
            ((s - -t * (5 + 17 * t ^ 2) / (3 + t ^ 2)) * (3 + t ^ 2)) := by ring
    _ = (25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1) *
          (9 * s * (3 + t ^ 2) - t * (55 * t ^ 2 + 27)) := by
      rw [h1, h2]
      ring

private lemma cubic_le_two_t_cubed {t s : ℝ} (ht : 0 < t)
    (hroot : 25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1 = 0) (hs : 0 ≤ s) :
    (1 - s ^ 2) * (s - t) ≤ 2 * t ^ 3 := by
  have hid := cubic_identity t s
  rw [hroot, zero_mul, zero_div, sub_eq_zero] at hid
  have hr : 0 < s - (-t * (5 + 17 * t ^ 2) / (3 + t ^ 2)) := by
    have hnum : 0 < t * (5 + 17 * t ^ 2) / (3 + t ^ 2) := by positivity
    have hneg : -t * (5 + 17 * t ^ 2) / (3 + t ^ 2) = -(t * (5 + 17 * t ^ 2) / (3 + t ^ 2)) := by
      ring
    linarith
  have hnn : 0 ≤ s ^ 3 - t * s ^ 2 - s + t + 2 * t ^ 3 := by
    rw [hid]
    exact mul_nonneg (sq_nonneg _) hr.le
  have hrew : (1 - s ^ 2) * (s - t) - 2 * t ^ 3 = -(s ^ 3 - t * s ^ 2 - s + t + 2 * t ^ 3) := by
    ring
  linarith

private lemma canonical_x_star_isNodeSet {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    IsNodeSet (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) :=
  canonical_four_isNodeSet (by linarith) (by linarith) ht1

private lemma x_star_lebesgueConstant {t : ℝ} (ht : 0 < t)
    (hroot : 25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1 = 0) :
    lebesgueConstant (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) = (1 + t ^ 2) / (1 - t ^ 2) := by
  have ht2 : t ^ 2 < 1 / 5 := t_sq_lt_one_fifth hroot
  have ht1 : t < 1 := by nlinarith
  have hnode := canonical_x_star_isNodeSet ht ht1
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have hle : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      lebesgueFunction (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) u ≤ (1 + t ^ 2) / (1 - t ^ 2) := by
    intro u hu
    rcases le_total u (-t) with hut | hut
    · rw [lebesgueFunction_four_left hnode.1 (by change (-1 : ℝ) ≤ u; exact hu.1)
        (by change u ≤ -t; exact hut)]
      have h0 : (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) 0 = -1 := rfl
      have h1 : (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) 1 = -t := rfl
      have h2 : (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) 2 = t := rfl
      have h3 : (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) 3 = 1 := rfl
      rw [h0, h1, h2, h3]
      have hcub := cubic_le_two_t_cubed ht hroot (by linarith : 0 ≤ -u)
      have hden : 0 < (t - -1) * (t - -t) * (1 - t) := by nlinarith
      rw [← sub_nonpos]
      have hid : 1 + 2 * (u - -1) * (-t - u) * (1 - u) / ((t - -1) * (t - -t) * (1 - t)) -
          (1 + t ^ 2) / (1 - t ^ 2) =
          2 * ((1 - (-u) ^ 2) * (-u - t) - 2 * t ^ 3) /
            ((t - -1) * (t - -t) * (1 - t)) := by
        rw [eq_div_iff hden.ne']
        calc (1 + 2 * (u - -1) * (-t - u) * (1 - u) / ((t - -1) * (t - -t) * (1 - t)) -
                (1 + t ^ 2) / (1 - t ^ 2)) *
              ((t - -1) * (t - -t) * (1 - t))
            = (t - -1) * (t - -t) * (1 - t) +
              2 * (u - -1) * (-t - u) * (1 - u) / ((t - -1) * (t - -t) * (1 - t)) *
                ((t - -1) * (t - -t) * (1 - t)) -
              ((1 + t ^ 2) / (1 - t ^ 2) * (1 - t ^ 2)) * (t - -t) := by ring
          _ = (t - -1) * (t - -t) * (1 - t) +
              2 * (u - -1) * (-t - u) * (1 - u) -
              (1 + t ^ 2) * (t - -t) := by
              rw [div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ h1t2.ne']
          _ = 2 * ((1 - (-u) ^ 2) * (-u - t) - 2 * t ^ 3) := by ring
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
    · rcases le_total u t with hut2 | hut2
      · rw [lebesgueFunction_four_mid (by linarith) (by linarith) ht1 hut hut2]
        have hden : 0 < (1 - (-t) ^ 2) * (1 - t ^ 2) := by
          have h1nt2 : 1 - (-t) ^ 2 = 1 - t ^ 2 := by ring
          rw [h1nt2]
          positivity
        rw [le_div_iff₀ h1t2]
        have : 1 + 2 * (u - -t) * (t - u) * (1 + -t * t + (-t + t) * u) /
            ((1 - (-t) ^ 2) * (1 - t ^ 2)) =
            (1 + t ^ 2 - 2 * u ^ 2) / (1 - t ^ 2) := by
          rw [eq_div_iff h1t2.ne']
          have h1nt2 : (1 - (-t) ^ 2) * (1 - t ^ 2) = (1 - t ^ 2) ^ 2 := by ring
          rw [h1nt2]
          have hsq : (1 - t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1t2.ne'
          rw [← mul_left_inj' h1t2.ne']
          calc (1 + 2 * (u - -t) * (t - u) * (1 + -t * t + (-t + t) * u) / (1 - t ^ 2) ^ 2) *
                (1 - t ^ 2) * (1 - t ^ 2)
              = (1 - t ^ 2) ^ 2 +
                2 * (u - -t) * (t - u) * (1 + -t * t + (-t + t) * u) / (1 - t ^ 2) ^ 2 *
                  (1 - t ^ 2) ^ 2 := by ring
            _ = (1 - t ^ 2) ^ 2 + 2 * (u - -t) * (t - u) * (1 + -t * t + (-t + t) * u) := by
                rw [div_mul_cancel₀ _ hsq]
            _ = (1 + t ^ 2 - 2 * u ^ 2) * (1 - t ^ 2) := by ring
        rw [this, div_mul_cancel₀ _ h1t2.ne']
        nlinarith [sq_nonneg u]
      · rw [lebesgueFunction_four_right hnode.1 (by change t ≤ u; exact hut2)
          (by change u ≤ 1; exact hu.2)]
        have h0 : (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) 0 = -1 := rfl
        have h1 : (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) 1 = -t := rfl
        have h2 : (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) 2 = t := rfl
        have h3 : (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) 3 = 1 := rfl
        rw [h0, h1, h2, h3]
        have hcub := cubic_le_two_t_cubed ht hroot (by linarith : 0 ≤ u)
        have hden : 0 < (-t - -1) * (t - -t) * (1 - -t) := by nlinarith
        rw [← sub_nonpos]
        have hid : 1 + 2 * (u - -1) * (u - t) * (1 - u) / ((-t - -1) * (t - -t) * (1 - -t)) -
            (1 + t ^ 2) / (1 - t ^ 2) =
            2 * ((1 - u ^ 2) * (u - t) - 2 * t ^ 3) /
              ((-t - -1) * (t - -t) * (1 - -t)) := by
          rw [eq_div_iff hden.ne']
          calc (1 + 2 * (u - -1) * (u - t) * (1 - u) / ((-t - -1) * (t - -t) * (1 - -t)) -
                  (1 + t ^ 2) / (1 - t ^ 2)) *
                ((-t - -1) * (t - -t) * (1 - -t))
              = (-t - -1) * (t - -t) * (1 - -t) +
                2 * (u - -1) * (u - t) * (1 - u) / ((-t - -1) * (t - -t) * (1 - -t)) *
                  ((-t - -1) * (t - -t) * (1 - -t)) -
                ((1 + t ^ 2) / (1 - t ^ 2) * (1 - t ^ 2)) * (t - -t) := by ring
            _ = (-t - -1) * (t - -t) * (1 - -t) +
                2 * (u - -1) * (u - t) * (1 - u) -
                (1 + t ^ 2) * (t - -t) := by
                rw [div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ h1t2.ne']
            _ = 2 * ((1 - u ^ 2) * (u - t) - 2 * t ^ 3) := by ring
        rw [hid]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hat0 : lebesgueFunction (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) 0 = (1 + t ^ 2) / (1 - t ^ 2) := by
    rw [lebesgueFunction_four_mid (by linarith) (by linarith) ht1 (by linarith) (by linarith)]
    have hden_eq : (1 - (-t) ^ 2) * (1 - t ^ 2) = (1 - t ^ 2) ^ 2 := by ring
    rw [hden_eq, eq_div_iff h1t2.ne', ← mul_left_inj' h1t2.ne']
    have hsq : (1 - t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1t2.ne'
    calc (1 + 2 * (0 - -t) * (t - 0) * (1 + -t * t + (-t + t) * 0) / (1 - t ^ 2) ^ 2) *
          (1 - t ^ 2) * (1 - t ^ 2)
        = (1 - t ^ 2) ^ 2 +
          2 * (0 - -t) * (t - 0) * (1 + -t * t + (-t + t) * 0) / (1 - t ^ 2) ^ 2 *
            (1 - t ^ 2) ^ 2 := by ring
      _ = (1 - t ^ 2) ^ 2 + 2 * (0 - -t) * (t - 0) * (1 + -t * t + (-t + t) * 0) := by
          rw [div_mul_cancel₀ _ hsq]
      _ = (1 + t ^ 2) * (1 - t ^ 2) := by ring
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact hle u hu
  · refine le_csSup ?_ ⟨0, ⟨by norm_num, by norm_num⟩, hat0⟩
    refine ⟨(1 + t ^ 2) / (1 - t ^ 2), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hle u hu

private lemma ratio_mono_on_small {t s₀ c : ℝ} (ht : 0 < t) (hs₀ : t < s₀) (ht2 : 3 * t ^ 2 < 1)
    (hc0 : 0 < c) (hct : c < t) :
    (s₀ - t) / (2 * t * (1 - t ^ 2)) < (s₀ - c) / (2 * c * (1 - c ^ 2)) := by
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hid : (s₀ - c) * (2 * t * (1 - t ^ 2)) - (s₀ - t) * (2 * c * (1 - c ^ 2)) =
      2 * (t - c) * (s₀ * (1 - t ^ 2 - t * c - c ^ 2) + c * t * (t + c)) := by ring
  have hpos1 : 0 < 1 - t ^ 2 - t * c - c ^ 2 := by nlinarith
  have hpos2 : 0 < 2 * (t - c) * (s₀ * (1 - t ^ 2 - t * c - c ^ 2) + c * t * (t + c)) := by
    exact mul_pos (by linarith) (add_pos (mul_pos (by linarith) hpos1) (by positivity))
  linarith

private lemma canonical_four_gt {t a b : ℝ} (ht : 0 < t)
    (hroot : 25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1 = 0)
    (ha : -1 < a) (hab : a < b) (hb : b < 1) (hne : ¬ (a = -t ∧ b = t)) :
    (1 + t ^ 2) / (1 - t ^ 2) < lebesgueConstant (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) := by
  have ht2 : t ^ 2 < 1 / 5 := t_sq_lt_one_fifth hroot
  have ht_half : t < 1 / 2 := by nlinarith only [ht, ht2]
  have ht1 : t < 1 := by linarith
  have h3t2 : 3 * t ^ 2 < 1 := by linarith
  have h1t2 : 0 < 1 - t ^ 2 := by linarith
  let z : Fin 4 → ℝ := ![(-1 : ℝ), a, b, 1]
  have hz_node : IsNodeSet z := canonical_four_isNodeSet ha hab hb
  have hbz := bddAbove_lebesgueFunction_four hz_node
  rcases le_total (2 * t) (b - a) with hwide | hnarrow
  · let c := (a + b) / 2
    let h := (b - a) / 2
    have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 := by dsimp only [c]; exact ⟨by linarith, by linarith⟩
    have hca : a ≤ c := by dsimp only [c]; linarith
    have hcb : c ≤ b := by dsimp only [c]; linarith
    have hth : t ≤ h := by dsimp only [h]; linarith
    have hh1 : h < 1 := by dsimp only [h]; linarith
    have hh0 : 0 < h := by dsimp only [h]; linarith
    have h1h2 : 0 < 1 - h ^ 2 := by nlinarith only [hh0, hh1]
    have h1a2 : 0 < 1 - a ^ 2 := by nlinarith only [ha, hab, hb]
    have h1b2 : 0 < 1 - b ^ 2 := by nlinarith only [ha, hab, hb]
    have hch2 : c ^ 2 + h ^ 2 < 1 := by
      have h1 : (c + h) ^ 2 < 1 := by
        have hc : c + h = b := by dsimp only [c, h]; ring
        rw [hc]
        nlinarith only [ha, hab, hb]
      have h2 : (c - h) ^ 2 < 1 := by
        have hc : c - h = a := by dsimp only [c, h]; ring
        rw [hc]
        nlinarith only [ha, hab, hb]
      have hid : c ^ 2 + h ^ 2 = ((c + h) ^ 2 + (c - h) ^ 2) / 2 := by ring
      linarith [hid, h1, h2]
    have hmid : lebesgueFunction z c =
        1 + 2 * (c - a) * (b - c) * (1 + a * b + (a + b) * c) / ((1 - a ^ 2) * (1 - b ^ 2)) :=
      lebesgueFunction_four_mid ha hab hb hca hcb
    have hdiff1 : 0 ≤ lebesgueFunction z c - (1 + h ^ 2) / (1 - h ^ 2) := by
      rw [hmid]
      have hid : 1 + 2 * (c - a) * (b - c) * (1 + a * b + (a + b) * c) / ((1 - a ^ 2) * (1 - b ^ 2)) -
          (1 + h ^ 2) / (1 - h ^ 2) =
          2 * h ^ 2 * c ^ 2 * (5 - h ^ 2 - c ^ 2) / ((1 - h ^ 2) * (1 - a ^ 2) * (1 - b ^ 2)) := by
        have hac' : a = c - h := by dsimp only [c, h]; ring
        have hbc' : b = c + h := by dsimp only [c, h]; ring
        have d1 : (1 - a ^ 2) * (1 - b ^ 2) ≠ 0 := (mul_pos h1a2 h1b2).ne'
        have d2 : 1 - h ^ 2 ≠ 0 := h1h2.ne'
        rw [eq_div_iff (mul_ne_zero (mul_ne_zero d2 h1a2.ne') h1b2.ne')]
        calc (1 + 2 * (c - a) * (b - c) * (1 + a * b + (a + b) * c) / ((1 - a ^ 2) * (1 - b ^ 2)) -
                (1 + h ^ 2) / (1 - h ^ 2)) * ((1 - h ^ 2) * (1 - a ^ 2) * (1 - b ^ 2))
            = (1 - h ^ 2) * (1 - a ^ 2) * (1 - b ^ 2) +
              (2 * (c - a) * (b - c) * (1 + a * b + (a + b) * c) / ((1 - a ^ 2) * (1 - b ^ 2)) *
                ((1 - a ^ 2) * (1 - b ^ 2))) * (1 - h ^ 2) -
              ((1 + h ^ 2) / (1 - h ^ 2) * (1 - h ^ 2)) * ((1 - a ^ 2) * (1 - b ^ 2)) := by ring
          _ = (1 - h ^ 2) * (1 - a ^ 2) * (1 - b ^ 2) +
              2 * (c - a) * (b - c) * (1 + a * b + (a + b) * c) * (1 - h ^ 2) -
              (1 + h ^ 2) * ((1 - a ^ 2) * (1 - b ^ 2)) := by
              rw [div_mul_cancel₀ _ d1, div_mul_cancel₀ _ d2]
          _ = 2 * h ^ 2 * c ^ 2 * (5 - h ^ 2 - c ^ 2) := by
              rw [hac', hbc']
              ring
      rw [hid]
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_pos (mul_pos h1h2 h1a2) h1b2).le
    have hdiff2 : 0 ≤ (1 + h ^ 2) / (1 - h ^ 2) - (1 + t ^ 2) / (1 - t ^ 2) := by
      have hid : (1 + h ^ 2) / (1 - h ^ 2) - (1 + t ^ 2) / (1 - t ^ 2) =
          2 * (h ^ 2 - t ^ 2) / ((1 - h ^ 2) * (1 - t ^ 2)) := by
        rw [eq_div_iff (mul_ne_zero h1h2.ne' h1t2.ne')]
        calc ((1 + h ^ 2) / (1 - h ^ 2) - (1 + t ^ 2) / (1 - t ^ 2)) * ((1 - h ^ 2) * (1 - t ^ 2))
            = ((1 + h ^ 2) / (1 - h ^ 2) * (1 - h ^ 2)) * (1 - t ^ 2) -
              ((1 + t ^ 2) / (1 - t ^ 2) * (1 - t ^ 2)) * (1 - h ^ 2) := by ring
          _ = (1 + h ^ 2) * (1 - t ^ 2) - (1 + t ^ 2) * (1 - h ^ 2) := by
              rw [div_mul_cancel₀ _ h1h2.ne', div_mul_cancel₀ _ h1t2.ne']
          _ = 2 * (h ^ 2 - t ^ 2) := by ring
      rw [hid]
      exact div_nonneg (by nlinarith only [hh0, ht, hth]) (mul_pos h1h2 h1t2).le
    have hstrict : (1 + t ^ 2) / (1 - t ^ 2) < lebesgueFunction z c := by
      by_cases hc0 : c = 0
      · have hth_strict : t < h := by
          by_contra hle
          have hteq : h = t := le_antisymm (le_of_not_gt hle) hth
          dsimp only [c, h] at hc0 hteq
          apply hne
          constructor <;> linarith
        have hpos2 : 0 < (1 + h ^ 2) / (1 - h ^ 2) - (1 + t ^ 2) / (1 - t ^ 2) := by
          have hid : (1 + h ^ 2) / (1 - h ^ 2) - (1 + t ^ 2) / (1 - t ^ 2) =
              2 * (h ^ 2 - t ^ 2) / ((1 - h ^ 2) * (1 - t ^ 2)) := by
            rw [eq_div_iff (mul_ne_zero h1h2.ne' h1t2.ne')]
            calc ((1 + h ^ 2) / (1 - h ^ 2) - (1 + t ^ 2) / (1 - t ^ 2)) * ((1 - h ^ 2) * (1 - t ^ 2))
                = ((1 + h ^ 2) / (1 - h ^ 2) * (1 - h ^ 2)) * (1 - t ^ 2) -
                  ((1 + t ^ 2) / (1 - t ^ 2) * (1 - t ^ 2)) * (1 - h ^ 2) := by ring
              _ = (1 + h ^ 2) * (1 - t ^ 2) - (1 + t ^ 2) * (1 - h ^ 2) := by
                  rw [div_mul_cancel₀ _ h1h2.ne', div_mul_cancel₀ _ h1t2.ne']
              _ = 2 * (h ^ 2 - t ^ 2) := by ring
          rw [hid]
          exact div_pos (by nlinarith only [hh0, ht, hth_strict]) (mul_pos h1h2 h1t2)
        linarith
      · have hpos1 : 0 < lebesgueFunction z c - (1 + h ^ 2) / (1 - h ^ 2) := by
          rw [hmid]
          have hid : 1 + 2 * (c - a) * (b - c) * (1 + a * b + (a + b) * c) / ((1 - a ^ 2) * (1 - b ^ 2)) -
              (1 + h ^ 2) / (1 - h ^ 2) =
              2 * h ^ 2 * c ^ 2 * (5 - h ^ 2 - c ^ 2) / ((1 - h ^ 2) * (1 - a ^ 2) * (1 - b ^ 2)) := by
            have hac' : a = c - h := by dsimp only [c, h]; ring
            have hbc' : b = c + h := by dsimp only [c, h]; ring
            have d1 : (1 - a ^ 2) * (1 - b ^ 2) ≠ 0 := (mul_pos h1a2 h1b2).ne'
            have d2 : 1 - h ^ 2 ≠ 0 := h1h2.ne'
            rw [eq_div_iff (mul_ne_zero (mul_ne_zero d2 h1a2.ne') h1b2.ne')]
            calc (1 + 2 * (c - a) * (b - c) * (1 + a * b + (a + b) * c) / ((1 - a ^ 2) * (1 - b ^ 2)) -
                    (1 + h ^ 2) / (1 - h ^ 2)) * ((1 - h ^ 2) * (1 - a ^ 2) * (1 - b ^ 2))
                = (1 - h ^ 2) * (1 - a ^ 2) * (1 - b ^ 2) +
                  (2 * (c - a) * (b - c) * (1 + a * b + (a + b) * c) / ((1 - a ^ 2) * (1 - b ^ 2)) *
                    ((1 - a ^ 2) * (1 - b ^ 2))) * (1 - h ^ 2) -
                  ((1 + h ^ 2) / (1 - h ^ 2) * (1 - h ^ 2)) * ((1 - a ^ 2) * (1 - b ^ 2)) := by ring
              _ = (1 - h ^ 2) * (1 - a ^ 2) * (1 - b ^ 2) +
                  2 * (c - a) * (b - c) * (1 + a * b + (a + b) * c) * (1 - h ^ 2) -
                  (1 + h ^ 2) * ((1 - a ^ 2) * (1 - b ^ 2)) := by
                  rw [div_mul_cancel₀ _ d1, div_mul_cancel₀ _ d2]
              _ = 2 * h ^ 2 * c ^ 2 * (5 - h ^ 2 - c ^ 2) := by
                  rw [hac', hbc']
                  ring
          rw [hid]
          have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
          exact div_pos (mul_pos (by positivity) (by linarith)) (mul_pos (mul_pos h1h2 h1a2) h1b2)
        linarith
    exact hstrict.trans_le (le_csSup hbz ⟨c, hc_mem, rfl⟩)
  · let s₀ := t * (4 + 9 * t ^ 2) / (3 + t ^ 2)
    have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
    have hts₀ : t < s₀ := by
      change t < t * (4 + 9 * t ^ 2) / (3 + t ^ 2)
      rw [lt_div_iff₀ (by positivity)]
      nlinarith only [ht, sq_nonneg t]
    have hs₀_1 : s₀ < 1 := by
      change t * (4 + 9 * t ^ 2) / (3 + t ^ 2) < 1
      rw [div_lt_iff₀ (by positivity)]
      have ht3 : 9 * t ^ 3 < 9 / 5 * t := by nlinarith only [ht, ht2]
      have hpol : t * (4 + 9 * t ^ 2) = 4 * t + 9 * t ^ 3 := by ring
      have h1m : 1 * (3 + t ^ 2) = 3 + t ^ 2 := one_mul _
      linarith [sq_nonneg t]
    have hs₀_eq : (1 - s₀ ^ 2) * (s₀ - t) = 2 * t ^ 3 := by
      have hid := cubic_identity t s₀
      rw [hroot, zero_mul, zero_div, sub_eq_zero] at hid
      have hss : s₀ - t * (4 + 9 * t ^ 2) / (3 + t ^ 2) = 0 := sub_self _
      rw [hss, zero_pow (by norm_num), zero_mul] at hid
      have hrew : (1 - s₀ ^ 2) * (s₀ - t) - 2 * t ^ 3 =
          -(s₀ ^ 3 - t * s₀ ^ 2 - s₀ + t + 2 * t ^ 3) := by ring
      linarith
    have hstar : (1 + t ^ 2) / (1 - t ^ 2) =
        1 + 2 * (1 - s₀ ^ 2) * (s₀ - t) / ((1 - t ^ 2) * (2 * t)) := by
      rw [mul_assoc 2, hs₀_eq, eq_comm]
      have hden_star : (1 - t ^ 2) * (2 * t) ≠ 0 := mul_ne_zero h1t2.ne' (by positivity)
      rw [← mul_left_inj' hden_star]
      calc (1 + 2 * (2 * t ^ 3) / ((1 - t ^ 2) * (2 * t))) * ((1 - t ^ 2) * (2 * t))
          = (1 - t ^ 2) * (2 * t) +
            2 * (2 * t ^ 3) / ((1 - t ^ 2) * (2 * t)) * ((1 - t ^ 2) * (2 * t)) := by ring
        _ = (1 - t ^ 2) * (2 * t) + 2 * (2 * t ^ 3) := by rw [div_mul_cancel₀ _ hden_star]
        _ = (1 + t ^ 2) * (2 * t) := by ring
        _ = ((1 + t ^ 2) / (1 - t ^ 2) * (1 - t ^ 2)) * (2 * t) := by rw [div_mul_cancel₀ _ h1t2.ne']
        _ = (1 + t ^ 2) / (1 - t ^ 2) * ((1 - t ^ 2) * (2 * t)) := by ring
    rcases le_total 0 (a + b) with hsum | hsum
    · have ha_gt : -t < a := by
        by_contra hle
        apply hne
        constructor <;> linarith
      have hs₀_mem : -s₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hleft : lebesgueFunction z (-s₀) =
          1 + 2 * (1 - s₀ ^ 2) * (a + s₀) / ((1 - b ^ 2) * (b - a)) := by
        rw [lebesgueFunction_four_left hz_node.1 (by change (-1 : ℝ) ≤ -s₀; linarith)
          (by change -s₀ ≤ a; linarith)]
        have h0 : z 0 = -1 := rfl
        have h1 : z 1 = a := rfl
        have h2 : z 2 = b := rfl
        have h3 : z 3 = 1 := rfl
        rw [h0, h1, h2, h3]
        ring
      have h1s₀2 : 0 < 1 - s₀ ^ 2 := by nlinarith only [hs₀_pos, hs₀_1]
      have hcmp : (s₀ - t) / ((1 - t ^ 2) * (2 * t)) < (a + s₀) / ((1 - b ^ 2) * (b - a)) := by
        rcases le_or_gt t b with htb | hbt
        · have h1b2 : 0 < 1 - b ^ 2 := by nlinarith only [ha, hab, hb]
          have hden_lt : (1 - b ^ 2) * (b - a) < (1 - t ^ 2) * (2 * t) := by
            rcases eq_or_lt_of_le htb with htb_eq | htb_lt
            · have hba_lt : b - a < 2 * t := by linarith
              have h1eq : 1 - b ^ 2 = 1 - t ^ 2 := by rw [htb_eq]
              rw [h1eq]
              exact mul_lt_mul_of_pos_left hba_lt h1t2
            · have h1 : 1 - b ^ 2 < 1 - t ^ 2 := by nlinarith only [ht, htb_lt]
              have hle1 : (1 - b ^ 2) * (b - a) ≤ (1 - b ^ 2) * (2 * t) :=
                mul_le_mul_of_nonneg_left hnarrow h1b2.le
              have hlt2 : (1 - b ^ 2) * (2 * t) < (1 - t ^ 2) * (2 * t) :=
                mul_lt_mul_of_pos_right h1 (by linarith)
              linarith
          have hden_t : 0 < (1 - t ^ 2) * (2 * t) := mul_pos h1t2 (by linarith)
          have hden_b : 0 < (1 - b ^ 2) * (b - a) := mul_pos h1b2 (sub_pos.mpr hab)
          rw [div_lt_div_iff₀ hden_t hden_b]
          have h1 : s₀ - t < a + s₀ := by linarith
          have h3 : 0 < a + s₀ := by linarith
          exact mul_lt_mul h1 hden_lt.le hden_b h3.le
        · have hb0 : 0 < b := by linarith
          have h1b2 : 0 < 1 - b ^ 2 := by nlinarith only [ha, hab, hb]
          have hsmall := ratio_mono_on_small ht hts₀ h3t2 hb0 hbt
          have hle1 : (s₀ - b) / (2 * b * (1 - b ^ 2)) ≤ (a + s₀) / ((1 - b ^ 2) * (b - a)) := by
            have hden_b : 0 < (1 - b ^ 2) * (b - a) := mul_pos h1b2 (sub_pos.mpr hab)
            rw [div_le_div_iff₀ (by positivity) hden_b]
            have hmul : (s₀ - b) * (b - a) ≤ (a + s₀) * (2 * b) := by
              have hdiff : (a + s₀) * (2 * b) - (s₀ - b) * (b - a) = (a + b) * (s₀ + b) := by ring
              have hprod : 0 ≤ (a + b) * (s₀ + b) := mul_nonneg hsum (by linarith)
              linarith
            calc (s₀ - b) * ((1 - b ^ 2) * (b - a))
                = (s₀ - b) * (b - a) * (1 - b ^ 2) := by ring
              _ ≤ (a + s₀) * (2 * b) * (1 - b ^ 2) := mul_le_mul_of_nonneg_right hmul h1b2.le
              _ = (a + s₀) * (2 * b * (1 - b ^ 2)) := by ring
          rw [mul_comm (1 - t ^ 2) (2 * t)]
          linarith
      have hstrict : (1 + t ^ 2) / (1 - t ^ 2) < lebesgueFunction z (-s₀) := by
        rw [hstar, hleft]
        have : 2 * (1 - s₀ ^ 2) * (s₀ - t) / ((1 - t ^ 2) * (2 * t)) <
            2 * (1 - s₀ ^ 2) * (a + s₀) / ((1 - b ^ 2) * (b - a)) := by
          have hfac : ∀ p q : ℝ, 2 * (1 - s₀ ^ 2) * p / q = (2 * (1 - s₀ ^ 2)) * (p / q) := by
            intros; ring
          rw [hfac, hfac]
          exact mul_lt_mul_of_pos_left hcmp (by positivity)
        linarith
      exact hstrict.trans_le (le_csSup hbz ⟨-s₀, hs₀_mem, rfl⟩)
    · have hb_lt : b < t := by
        by_contra hle
        apply hne
        constructor <;> linarith
      have hs₀_mem : s₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hright : lebesgueFunction z s₀ =
          1 + 2 * (1 - s₀ ^ 2) * (s₀ - b) / ((1 - a ^ 2) * (b - a)) := by
        rw [lebesgueFunction_four_right hz_node.1 (by change b ≤ s₀; linarith)
          (by change s₀ ≤ 1; linarith)]
        have h0 : z 0 = -1 := rfl
        have h1 : z 1 = a := rfl
        have h2 : z 2 = b := rfl
        have h3 : z 3 = 1 := rfl
        rw [h0, h1, h2, h3]
        ring
      have h1s₀2 : 0 < 1 - s₀ ^ 2 := by nlinarith only [hs₀_pos, hs₀_1]
      have hcmp : (s₀ - t) / ((1 - t ^ 2) * (2 * t)) < (s₀ - b) / ((1 - a ^ 2) * (b - a)) := by
        rcases le_or_gt a (-t) with hat | hta
        · have h1a2 : 0 < 1 - a ^ 2 := by nlinarith only [ha, hab, hb]
          have hden_lt : (1 - a ^ 2) * (b - a) < (1 - t ^ 2) * (2 * t) := by
            rcases eq_or_lt_of_le hat with hat_eq | hat_lt
            · have hba_lt : b - a < 2 * t := by linarith
              have h1eq : 1 - a ^ 2 = 1 - t ^ 2 := by rw [hat_eq]; ring
              rw [h1eq]
              exact mul_lt_mul_of_pos_left hba_lt h1t2
            · have h1 : 1 - a ^ 2 < 1 - t ^ 2 := by nlinarith only [ht, hat_lt]
              have hle1 : (1 - a ^ 2) * (b - a) ≤ (1 - a ^ 2) * (2 * t) :=
                mul_le_mul_of_nonneg_left hnarrow h1a2.le
              have hlt2 : (1 - a ^ 2) * (2 * t) < (1 - t ^ 2) * (2 * t) :=
                mul_lt_mul_of_pos_right h1 (by linarith)
              linarith
          have hden_t : 0 < (1 - t ^ 2) * (2 * t) := mul_pos h1t2 (by linarith)
          have hden_a : 0 < (1 - a ^ 2) * (b - a) := mul_pos h1a2 (sub_pos.mpr hab)
          rw [div_lt_div_iff₀ hden_t hden_a]
          have h1 : s₀ - t < s₀ - b := by linarith
          have h3 : 0 < s₀ - b := by linarith
          exact mul_lt_mul h1 hden_lt.le hden_a h3.le
        · have ha0 : a < 0 := by linarith
          have hc0 : 0 < -a := by linarith
          have hct : -a < t := by linarith
          have h1a2 : 0 < 1 - a ^ 2 := by nlinarith only [ha, hab, hb]
          have hsmall := ratio_mono_on_small ht hts₀ h3t2 hc0 hct
          have hle1 : (s₀ - -a) / (2 * -a * (1 - (-a) ^ 2)) ≤
              (s₀ - b) / ((1 - a ^ 2) * (b - a)) := by
            have hna2 : 0 < 1 - (-a) ^ 2 := by
              have : 1 - (-a) ^ 2 = 1 - a ^ 2 := by ring
              linarith
            have hden_a : 0 < (1 - a ^ 2) * (b - a) := mul_pos h1a2 (sub_pos.mpr hab)
            rw [div_le_div_iff₀ (mul_pos (by positivity) hna2) hden_a]
            have : (1 - (-a) ^ 2) = 1 - a ^ 2 := by ring
            rw [this]
            have hmul : (s₀ - -a) * (b - a) ≤ (s₀ - b) * (2 * -a) := by
              have hdiff : (s₀ - b) * (2 * -a) - (s₀ - -a) * (b - a) = -(a + b) * (s₀ - a) := by ring
              have hprod : 0 ≤ -(a + b) * (s₀ - a) := mul_nonneg (by linarith) (by linarith)
              linarith
            calc (s₀ - -a) * ((1 - a ^ 2) * (b - a))
                = (s₀ - -a) * (b - a) * (1 - a ^ 2) := by ring
              _ ≤ (s₀ - b) * (2 * -a) * (1 - a ^ 2) := mul_le_mul_of_nonneg_right hmul h1a2.le
              _ = (s₀ - b) * (2 * -a * (1 - a ^ 2)) := by ring
          rw [mul_comm (1 - t ^ 2) (2 * t)]
          linarith
      have hstrict : (1 + t ^ 2) / (1 - t ^ 2) < lebesgueFunction z s₀ := by
        rw [hstar, hright]
        have : 2 * (1 - s₀ ^ 2) * (s₀ - t) / ((1 - t ^ 2) * (2 * t)) <
            2 * (1 - s₀ ^ 2) * (s₀ - b) / ((1 - a ^ 2) * (b - a)) := by
          have hfac : ∀ p q : ℝ, 2 * (1 - s₀ ^ 2) * p / q = (2 * (1 - s₀ ^ 2)) * (p / q) := by
            intros; ring
          rw [hfac, hfac]
          exact mul_lt_mul_of_pos_left hcmp (by positivity)
        linarith
      exact hstrict.trans_le (le_csSup hbz ⟨s₀, hs₀_mem, rfl⟩)

theorem solution : type_of% @Erdos1129.erdos_1129.variants.four_nodes := by
  intro t ht hroot
  have ht2 : t ^ 2 < 1 / 5 := t_sq_lt_one_fifth hroot
  have ht1 : t < 1 := by nlinarith
  have hnode := canonical_x_star_isNodeSet ht ht1
  have hcan_star : IsCanonical (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) :=
    ⟨hnode, ⟨0, rfl⟩, ⟨3, rfl⟩⟩
  have hlc_star := x_star_lebesgueConstant ht hroot
  refine ⟨?_, hlc_star⟩
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hcan, hmin⟩
    have hx0 : x 0 = -1 := by
      rcases hcan.2.1 with ⟨i, hi⟩
      fin_cases i
      · exact hi
      · change x 1 = -1 at hi; have := hcan.1.1 (by decide : (0 : Fin 4) < 1); linarith [(hcan.1.2 0).1]
      · change x 2 = -1 at hi; have := hcan.1.1 (by decide : (0 : Fin 4) < 2); linarith [(hcan.1.2 0).1]
      · change x 3 = -1 at hi; have := hcan.1.1 (by decide : (0 : Fin 4) < 3); linarith [(hcan.1.2 0).1]
    have hx3 : x 3 = 1 := by
      rcases hcan.2.2 with ⟨i, hi⟩
      fin_cases i
      · change x 0 = 1 at hi; have := hcan.1.1 (by decide : (0 : Fin 4) < 3); linarith [(hcan.1.2 3).2]
      · change x 1 = 1 at hi; have := hcan.1.1 (by decide : (1 : Fin 4) < 3); linarith [(hcan.1.2 3).2]
      · change x 2 = 1 at hi; have := hcan.1.1 (by decide : (2 : Fin 4) < 3); linarith [(hcan.1.2 3).2]
      · exact hi
    have hxeq : x = ![(-1 : ℝ), x 1, x 2, 1] := by
      ext i
      fin_cases i
      · change x 0 = -1; exact hx0
      · rfl
      · rfl
      · change x 3 = 1; exact hx3
    have hlc_le : lebesgueConstant x ≤ (1 + t ^ 2) / (1 - t ^ 2) := by
      have := hmin.2 ![(-1 : ℝ), -t, t, 1] hnode
      linarith
    have ha : -1 < x 1 := by
      have := hcan.1.1 (by decide : (0 : Fin 4) < 1)
      linarith
    have hab : x 1 < x 2 := hcan.1.1 (by decide : (1 : Fin 4) < 2)
    have hb : x 2 < 1 := by
      have := hcan.1.1 (by decide : (2 : Fin 4) < 3)
      linarith
    have hpair : x 1 = -t ∧ x 2 = t := by
      by_contra hne
      have hgt := canonical_four_gt ht hroot ha hab hb hne
      rw [← hxeq] at hgt
      linarith
    ext i
    fin_cases i
    · change x 0 = -1; exact hx0
    · change x 1 = -t; exact hpair.1
    · change x 2 = t; exact hpair.2
    · change x 3 = 1; exact hx3
  · rintro rfl
    refine ⟨hcan_star, hnode, fun y hy => ?_⟩
    rw [hlc_star]
    obtain ⟨a, b, ha, hab, hb, hle⟩ := affine_rescale_le hy
    by_cases hpair : a = -t ∧ b = t
    · rw [hpair.1, hpair.2, hlc_star] at hle
      exact hle
    · exact (canonical_four_gt ht hroot ha hab hb hpair).le.trans hle

end Submission
