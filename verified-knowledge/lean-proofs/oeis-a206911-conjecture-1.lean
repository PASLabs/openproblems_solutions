import FormalConjectures.OEIS.«206911»
namespace Submission

open Real

lemma seq32 : eulerMascheroniSeq' 32 < 0.6 := by
  have h1 : eulerMascheroniSeq' 32 = (harmonic 32 : ℝ) - log 32 := by
    rw [eulerMascheroniSeq']; norm_num
  have hl : log (32 : ℝ) = 5 * log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_gt_d9
  have hH : (harmonic 32 : ℝ) = ((harmonic 32 : ℚ) : ℝ) := rfl
  have hq : harmonic 32 < (40586 / 10000 : ℚ) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hq' : ((harmonic 32 : ℚ) : ℝ) < ((40586 / 10000 : ℚ) : ℝ) := Rat.cast_lt.mpr hq
  push_cast at hq'
  rw [h1, hl]; linarith

lemma exp06 : exp 0.6 < 1.8222 := by
  have := Real.exp_bound' (x := 0.6) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  refine lt_of_le_of_lt this ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma step (n : ℕ) (hn : 5 ≤ n) :
    exp (harmonic n : ℝ) + 1 ≤ exp (harmonic (n + 1) : ℝ) ∧
      exp (harmonic (n + 1) : ℝ) < exp (harmonic n : ℝ) + 2 := by
  set y := exp (harmonic n : ℝ) with hy
  set t : ℝ := 1 / ((n : ℝ) + 1) with ht
  have hn' : (6 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have tpos : 0 < t := by rw [ht]; positivity
  have tle : t ≤ 1 / 6 := by
    rw [ht]; exact one_div_le_one_div_of_le (by norm_num) hn'
  have ht1 : t * ((n : ℝ) + 1) = 1 := by rw [ht]; field_simp
  have hz : exp (harmonic (n + 1) : ℝ) = y * exp t := by
    rw [hy, ← Real.exp_add, harmonic_succ]; push_cast; rw [ht]; ring_nf
  rw [hz]
  -- lower bound on y
  have ylo : (n : ℝ) + 1 ≤ y := by
    have := log_add_one_le_harmonic n
    rw [hy]
    calc ((n : ℝ) + 1) = exp (log ((n + 1 : ℕ) : ℝ)) := by
          rw [Real.exp_log (by positivity)]; push_cast; ring
      _ ≤ _ := Real.exp_le_exp.mpr this
  -- upper bound on y
  have yhi : y < exp 0.6 * ((n : ℝ) + 1) := by
    have h1 := eulerMascheroniSeq_lt_eulerMascheroniSeq' n 32
    have h2 := seq32
    rw [eulerMascheroniSeq] at h1
    have h3 : (harmonic n : ℝ) < 0.6 + log ((n : ℝ) + 1) := by linarith
    rw [hy]
    calc exp (harmonic n : ℝ) < exp (0.6 + log ((n : ℝ) + 1)) := Real.exp_lt_exp.mpr h3
      _ = _ := by rw [Real.exp_add, Real.exp_log hpos]
  have elo : t + 1 ≤ exp t := Real.add_one_le_exp t
  have ehi : exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 * 4 / 18 := by
    have := Real.exp_bound' tpos.le (by linarith) (n := 3) (by norm_num)
    refine this.trans (le_of_eq ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have ypos : 0 < y := by rw [hy]; exact Real.exp_pos _
  constructor
  · have : y * t ≥ 1 := by nlinarith
    nlinarith
  · have e6 := exp06
    -- y * (exp t - 1) ≤ y * t * (1 + t/2 + 2 t^2/9) < exp 0.6 * (1 + t/2 + 2t^2/9)
    have hq : 0 < 1 + t / 2 + 2 * t ^ 2 / 9 := by positivity
    have h1 : y * (exp t - 1) ≤ y * t * (1 + t / 2 + 2 * t ^ 2 / 9) := by
      have : exp t - 1 ≤ t * (1 + t / 2 + 2 * t ^ 2 / 9) := by nlinarith
      nlinarith
    have h2 : y * t < exp 0.6 := by
      have := mul_lt_mul_of_pos_right yhi tpos
      rw [mul_assoc, mul_comm ((n : ℝ) + 1) t, ht1, mul_one] at this
      exact this
    have h3 : 1 + t / 2 + 2 * t ^ 2 / 9 ≤ 1 + 1 / 12 + 2 / 324 := by nlinarith
    have h4 : y * t * (1 + t / 2 + 2 * t ^ 2 / 9) < 1.8222 * (1 + 1 / 12 + 2 / 324) := by
      have yt : 0 < y * t := by positivity
      calc y * t * (1 + t / 2 + 2 * t ^ 2 / 9) ≤ y * t * (1 + 1 / 12 + 2 / 324) :=
            mul_le_mul_of_nonneg_left h3 yt.le
        _ < 1.8222 * (1 + 1 / 12 + 2 / 324) := by
            apply mul_lt_mul_of_pos_right (h2.trans e6); norm_num
    nlinarith

theorem solution : type_of% @OeisA206911.conjecture_1 := by
  intro n hn
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with h | h | h | h | h
  · subst h; right; simp [OeisA206911.diff, OeisA206911.a_1, OeisA206911.a_2]
  · subst h; right; simp [OeisA206911.diff, OeisA206911.a_2, OeisA206911.a_3]
  · subst h; right; simp [OeisA206911.diff, OeisA206911.a_3, OeisA206911.a_4]
  · subst h; left; simp [OeisA206911.diff, OeisA206911.a_4, OeisA206911.a_5]
  obtain ⟨hlo, hhi⟩ := step n h
  set y := exp (harmonic n : ℝ)
  set z := exp (harmonic (n + 1) : ℝ)
  have y1 : 1 ≤ y := by
    have := Real.add_one_le_exp (harmonic n : ℝ)
    have : (0 : ℝ) ≤ harmonic n := by
      refine le_trans (Real.log_nonneg ?_) (log_add_one_le_harmonic n)
      push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith
  have fy : 0 ≤ ⌊y - 1⌋ := Int.floor_nonneg.mpr (by linarith)
  have fz : 0 ≤ ⌊z - 1⌋ := Int.floor_nonneg.mpr (by linarith)
  have lo : ⌊y - 1⌋ + 1 ≤ ⌊z - 1⌋ := by
    rw [← Int.floor_add_one]; exact Int.floor_le_floor (by linarith)
  have hi : ⌊z - 1⌋ ≤ ⌊y - 1⌋ + 2 := by
    have : ⌊y - 1⌋ + 2 = ⌊y - 1 + 2⌋ := by
      rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast]
    rw [this]; exact Int.floor_le_floor (by linarith)
  have hd : OeisA206911.diff n = 1 + ⌊z - 1⌋ - ⌊y - 1⌋ := by
    simp only [OeisA206911.diff, OeisA206911.a]
    push_cast
    rw [Int.toNat_of_nonneg fy, Int.toNat_of_nonneg fz]
    ring
  rw [hd]; omega

end Submission
