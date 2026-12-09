import FormalConjectures.OptimizationConstants.«7a»
namespace Submission
open Filter NNReal ENNReal

lemma big_den {x : ℝ} (hx : Irrational x) (N : ℕ) :
    ∃ q : ℚ, |x - q| < 1 / (q.den : ℝ) ^ 2 ∧ N ≤ q.den := by
  by_contra hc
  push_neg at hc
  apply Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx
  have hsub : {q : ℚ | |x - q| < 1 / (q.den : ℝ) ^ 2} ⊆
      Set.image (fun p : ℤ × ℕ => (p.1 : ℚ) / p.2)
        (Set.Icc (-(((⌈|x|⌉₊ + 1) * N : ℕ) : ℤ)) (((⌈|x|⌉₊ + 1) * N : ℕ) : ℤ) ×ˢ Set.Iio N) := by
    intro q hq
    have hd := hc q hq
    have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
    have h1 : |x - q| < 1 := lt_of_lt_of_le hq (by
      rw [div_le_one (by positivity)]; nlinarith)
    have hq2 : |(q : ℝ)| < |x| + 1 := by
      have := abs_sub_abs_le_abs_sub (q : ℝ) x
      rw [abs_sub_comm] at this
      linarith
    have hc2 : |x| ≤ (⌈|x|⌉₊ : ℝ) := Nat.le_ceil _
    have hnum : (q.num : ℝ) = q * q.den := by rw [Rat.cast_def]; field_simp
    have hdN : (q.den : ℝ) ≤ N := by exact_mod_cast hd.le
    have hb : |(q.num : ℝ)| ≤ (((⌈|x|⌉₊ + 1) * N : ℕ) : ℝ) := by
      rw [hnum, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < q.den)]
      push_cast
      have := abs_nonneg (q : ℝ)
      nlinarith
    obtain ⟨hb1, hb2⟩ := abs_le.mp hb
    refine ⟨(q.num, q.den), ⟨⟨?_, ?_⟩, hd⟩, Rat.num_div_den q⟩
    · have : (-(((⌈|x|⌉₊ + 1) * N : ℕ) : ℤ) : ℝ) ≤ (q.num : ℝ) := by push_cast at hb1 ⊢; linarith
      exact_mod_cast this
    · exact_mod_cast hb2
  exact (((Set.finite_Icc _ _).prod (Set.finite_Iio _)).image _).subset hsub

lemma lw2 {x : ℝ} (hx : Irrational x) : LiouvilleWith 2 x := by
  refine ⟨1, Filter.frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨q, hq, hN⟩ := big_den hx N
  refine ⟨q.den, hN, q.num, ?_, ?_⟩
  · intro h
    exact hx ⟨q, by rw [h, Rat.cast_def]⟩
  · rw [show ((q.num : ℝ) / ((q.den : ℕ) : ℝ)) = (q : ℝ) by rw [Rat.cast_def], Real.rpow_two]
    exact hq

theorem solution : type_of% @Constant7a.two_le_irrationalityExponent := by
  intro x hx
  rw [Constant7a.le_irrationalityExponent_iff]
  intro z hz
  apply (lw2 hx).mono
  have h2 : z < 2 := by exact_mod_cast hz
  exact_mod_cast h2.le
end Submission
