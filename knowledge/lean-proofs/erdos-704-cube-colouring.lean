import FormalConjectures.ErdosProblems.«704»
namespace Submission

theorem solution : type_of% @Erdos704.erdos_704.variants.cube_colouring := by
  intro n
  set q := ⌈Real.sqrt n⌉₊ + 1 with hq
  haveI : NeZero q := ⟨by omega⟩
  have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hqR : (q : ℝ) = ⌈Real.sqrt n⌉₊ + 1 := by rw [hq]; push_cast; ring
  have hceil : Real.sqrt n ≤ (⌈Real.sqrt n⌉₊ : ℝ) := Nat.le_ceil _
  let C : (Erdos704.unitDistanceGraph n).Coloring (Fin n → ZMod q) :=
    SimpleGraph.Coloring.mk (fun x i => ((⌊x i * Real.sqrt n⌋ : ℤ) : ZMod q)) (by
      intro x y hxy hc
      have hd : dist x y = 1 := hxy
      by_cases hall : ∀ i, ⌊x i * Real.sqrt n⌋ = ⌊y i * Real.sqrt n⌋
      · rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0
          rw [EuclideanSpace.dist_eq] at hd
          simp at hd
        · have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hpos)
          have hi : ∀ i, dist (x i) (y i) ^ 2 < 1 / n := by
            intro i
            have h0 := Int.abs_sub_lt_one_of_floor_eq_floor (hall i)
            rw [← sub_mul, abs_mul, abs_of_pos hsn] at h0
            rw [Real.dist_eq]
            have h1 : |x i - y i| < 1 / Real.sqrt n := by rw [lt_div_iff₀ hsn]; exact h0
            have h2 : |x i - y i| ^ 2 < (1 / Real.sqrt n) ^ 2 := by
              have := abs_nonneg (x i - y i)
              exact pow_lt_pow_left₀ h1 this (by norm_num)
            rwa [div_pow, Real.sq_sqrt (by positivity), one_pow] at h2
          have hsum : ∑ i, dist (x i) (y i) ^ 2 < 1 := by
            calc ∑ i, dist (x i) (y i) ^ 2 < ∑ i : Fin n, (1 / n : ℝ) :=
                  Finset.sum_lt_sum_of_nonempty ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ (fun i _ => hi i)
              _ = 1 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have : (0 : ℝ) < n := by exact_mod_cast hpos
                field_simp
          rw [EuclideanSpace.dist_eq] at hd
          have : Real.sqrt (∑ i, dist (x i) (y i) ^ 2) < 1 := by
            rw [Real.sqrt_lt' one_pos]; simpa using hsum
          linarith
      · push_neg at hall
        obtain ⟨i, hi⟩ := hall
        obtain ⟨c, hc'⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).1 (congrFun hc i)
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [mul_zero, sub_eq_zero] at hc'
          exact hi hc'.symm
        have hfl : (q : ℤ) ≤ |⌊y i * Real.sqrt n⌋ - ⌊x i * Real.sqrt n⌋| := by
          rw [hc', abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)]
          have := Int.one_le_abs hc0
          nlinarith
        have hle : dist (x i) (y i) ≤ 1 := hd ▸ PiLp.dist_apply_le x y i
        rw [Real.dist_eq] at hle
        have hAB : |y i * Real.sqrt n - x i * Real.sqrt n| ≤ Real.sqrt n := by
          rw [← sub_mul, abs_mul, abs_of_nonneg hs, abs_sub_comm]
          nlinarith [abs_nonneg (x i - y i)]
        have hA1 := Int.floor_le (x i * Real.sqrt n)
        have hA2 := Int.lt_floor_add_one (x i * Real.sqrt n)
        have hB1 := Int.floor_le (y i * Real.sqrt n)
        have hB2 := Int.lt_floor_add_one (y i * Real.sqrt n)
        have hab := abs_le.1 hAB
        rcases le_abs'.1 hfl with h | h
        · have h' : ((⌊y i * Real.sqrt n⌋ - ⌊x i * Real.sqrt n⌋ : ℤ) : ℝ) ≤ -((q : ℤ) : ℝ) := by
            exact_mod_cast h
          push_cast at h'
          linarith
        · have h' : ((q : ℤ) : ℝ) ≤ ((⌊y i * Real.sqrt n⌋ - ⌊x i * Real.sqrt n⌋ : ℤ) : ℝ) := by
            exact_mod_cast h
          push_cast at h'
          linarith)
  refine ⟨q ^ n, ?_, ?_⟩
  · simpa [ZMod.card] using C.colorable
  · push_cast
    apply pow_le_pow_left₀ (by positivity)
    rw [hqR]
    have := Nat.ceil_lt_add_one hs
    linarith
end Submission
