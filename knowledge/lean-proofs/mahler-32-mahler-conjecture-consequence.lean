import FormalConjectures.Wikipedia.Mahler32
namespace Submission
open Filter
lemma sInf_aux (S : Set ℝ) (a b : ℝ) (ha : a ∈ S) (hab : a ≤ b) (hb : 0 ≤ b) : sInf S ≤ b := by
  by_cases h : BddBelow S
  · exact (csInf_le h ha).trans hab
  · rw [Real.sInf_of_not_bddBelow h]; exact hb
theorem solution : type_of% @Mahler32.mahler_conjecture.variants.consequence := by
  intro H x hx
  obtain ⟨hx0, hxn⟩ := hx
  have hlo : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => Int.fract (x * (3 / 2 : ℝ) ^ n)) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n => Int.fract_nonneg _)⟩
  have hhi : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => Int.fract (x * (3 / 2 : ℝ) ^ n)) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n => (Int.fract_lt_one _).le)⟩
  have h1 : atTop.limsup (fun n : ℕ => Int.fract (x * (3 / 2 : ℝ) ^ n)) ≤ 1 / 2 :=
    limsup_le_of_le hlo.isCoboundedUnder_le (eventually_atTop.mpr ⟨1, fun n hn => (hxn n hn).le⟩)
  have h2 : 0 ≤ atTop.liminf (fun n : ℕ => Int.fract (x * (3 / 2 : ℝ) ^ n)) :=
    le_liminf_of_le hhi.isCoboundedUnder_ge (Eventually.of_forall fun n => Int.fract_nonneg _)
  have hΩ : Mahler32.Ω (3 / 2) ≤ 1 / 2 := by
    unfold Mahler32.Ω
    exact sInf_aux _ _ _ ⟨x, hx0, rfl⟩ (by linarith) (by norm_num)
  linarith
end Submission
