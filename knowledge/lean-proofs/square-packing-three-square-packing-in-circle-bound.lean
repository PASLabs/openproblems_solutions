import FormalConjectures.Wikipedia.SquarePacking
namespace Submission
open SquarePacking EuclideanGeometry
theorem mem_img (a b : ℝ) (p : ℝ²) :
    p ∈ Set.image (IsometryEquiv.addRight (!₂[a, b] : ℝ²)) UnitSquare ↔
      (a < p 0 ∧ p 0 < a + 1) ∧ (b < p 1 ∧ p 1 < b + 1) := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simp only [UnitSquare, Square, Set.mem_ofPred_eq] at hq
    obtain ⟨h1, h2, h3, h4⟩ := hq
    simp only [IsometryEquiv.addRight_apply, PiLp.add_apply, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨p - !₂[a, b], ?_, by simp⟩
    simp only [UnitSquare, Square, Set.mem_ofPred_eq, PiLp.sub_apply, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
noncomputable def X : Fin 3 → ℝ := ![-1, 0, -1 / 2]
noncomputable def Y : Fin 3 → ℝ := ![-13 / 16, -13 / 16, 3 / 16]
theorem solution : type_of% @SquarePacking.three_square_packing_in_circle_bound := by
  refine ⟨⟨fun i => IsometryEquiv.addRight (!₂[X i, Y i] : ℝ²), ?_, ?_⟩⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro p hp hq
    rw [mem_img] at hp hq
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hq
    fin_cases i <;> fin_cases j <;> simp [X, Y] at hij a1 a2 a3 a4 b1 b2 b3 b4 <;> linarith
  · intro i p hp
    rw [mem_img] at hp
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
    have hs : (((5 * NNReal.sqrt 17) / 16 : NNReal) : ℝ) ^ 2 = 425 / 256 := by
      push_cast
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simp only [SquarePacking.Circle, Set.mem_ofPred_eq]
    rw [hs]
    fin_cases i <;> simp [X, Y] at a1 a2 a3 a4 <;> nlinarith
end Submission
