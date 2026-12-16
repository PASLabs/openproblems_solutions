import FormalConjectures.Wikipedia.ButsonHadamardMatrix
namespace Submission

open ButsonHadamardMatrix

noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma ω_sq : ω ^ 2 = -1 - ω := by
  apply Complex.ext
  · simp [ω, sq]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · simp [ω, sq]
    ring

lemma star_ω : star ω = -1 - ω := by
  apply Complex.ext
  · simp [ω]
    norm_num
  · simp [ω]

lemma cube_root_cases {z : ℂ} (hz : z ^ 3 = 1) :
    z = 1 ∨ z = ω ∨ z = -1 - ω := by
  have hprod : (z - 1) * ((z - ω) * (z - (-1 - ω))) = 0 := by
    calc (z - 1) * ((z - ω) * (z - (-1 - ω)))
        = z ^ 3 - 1 - (z - 1) * (ω ^ 2 + ω + 1) := by ring
      _ = 0 := by rw [hz, ω_sq]; ring
  rcases mul_eq_zero.mp hprod with h1 | h23
  · exact Or.inl (sub_eq_zero.mp h1)
  · rcases mul_eq_zero.mp h23 with h2 | h3
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

def InZOmega (z : ℂ) : Prop := ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * ω

lemma inZOmega_zero : InZOmega 0 := ⟨0, 0, by simp⟩

lemma inZOmega_one : InZOmega 1 := ⟨1, 0, by simp⟩

lemma inZOmega_omega : InZOmega ω := ⟨0, 1, by simp⟩

lemma inZOmega_omega_sq : InZOmega (-1 - ω) := ⟨-1, -1, by push_cast; ring⟩

lemma inZOmega_add {x y : ℂ} (hx : InZOmega x) (hy : InZOmega y) : InZOmega (x + y) := by
  rcases hx with ⟨a, b, rfl⟩
  rcases hy with ⟨c, d, rfl⟩
  exact ⟨a + c, b + d, by push_cast; ring⟩

lemma inZOmega_neg {x : ℂ} (hx : InZOmega x) : InZOmega (-x) := by
  rcases hx with ⟨a, b, rfl⟩
  exact ⟨-a, -b, by push_cast; ring⟩

lemma inZOmega_mul {x y : ℂ} (hx : InZOmega x) (hy : InZOmega y) : InZOmega (x * y) := by
  rcases hx with ⟨a, b, rfl⟩
  rcases hy with ⟨c, d, rfl⟩
  refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
  calc ((a : ℂ) + (b : ℂ) * ω) * ((c : ℂ) + (d : ℂ) * ω)
      = (a : ℂ) * (c : ℂ) + ((a : ℂ) * (d : ℂ) + (b : ℂ) * (c : ℂ)) * ω +
          (b : ℂ) * (d : ℂ) * ω ^ 2 := by ring
    _ = (a : ℂ) * (c : ℂ) + ((a : ℂ) * (d : ℂ) + (b : ℂ) * (c : ℂ)) * ω +
          (b : ℂ) * (d : ℂ) * (-1 - ω) := by rw [ω_sq]
    _ = ((a * c - b * d : ℤ) : ℂ) + ((a * d + b * c - b * d : ℤ) : ℂ) * ω := by push_cast; ring

lemma inZOmega_of_cube_eq_one {z : ℂ} (hz : z ^ 3 = 1) : InZOmega z := by
  rcases cube_root_cases hz with rfl | rfl | rfl
  · exact inZOmega_one
  · exact inZOmega_omega
  · exact inZOmega_omega_sq

lemma inZOmega_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, InZOmega (f i)) : InZOmega (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inZOmega_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact inZOmega_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma inZOmega_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, InZOmega (f i)) : InZOmega (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inZOmega_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inZOmega_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma inZOmega_zsmul_unit (u : ℤˣ) {x : ℂ} (hx : InZOmega x) : InZOmega (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hx
  · simpa using inZOmega_neg hx

lemma inZOmega_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, InZOmega (M i j)) : InZOmega M.det := by
  rw [Matrix.det_apply]
  refine inZOmega_sum Finset.univ _ fun σ _ => ?_
  exact inZOmega_zsmul_unit (Equiv.Perm.sign σ)
    (inZOmega_prod Finset.univ _ fun i _ => hM (σ i) i)

lemma eisenstein_mod_five (a b : ℤ) (h : (5 : ℤ) ∣ a ^ 2 - a * b + b ^ 2) :
    (5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ b := by
  have hz : ((a : ZMod 5) ^ 2 - (a : ZMod 5) * (b : ZMod 5) + (b : ZMod 5) ^ 2) = 0 := by
    have h1 : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 5) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 - a * b + b ^ 2) 5).mpr h
    simpa using h1
  have hcheck : ∀ x y : ZMod 5, x ^ 2 - x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨hza, hzb⟩ := hcheck (a : ZMod 5) (b : ZMod 5) hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp hza,
         (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp hzb⟩

lemma no_eisenstein_odd_five_pow : ∀ m : ℕ, ∀ a b : ℤ,
    a ^ 2 - a * b + b ^ 2 = 5 ^ (2 * m + 1) * 3 ^ 15 → False := by
  intro m
  induction m with
  | zero =>
    intro a b hab
    have hdvd : (5 : ℤ) ∣ a ^ 2 - a * b + b ^ 2 := ⟨3 ^ 15, by rw [hab]; norm_num⟩
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := eisenstein_mod_five a b hdvd
    have h25 : 25 * (a' ^ 2 - a' * b' + b' ^ 2) = 5 * 3 ^ 15 := by
      calc 25 * (a' ^ 2 - a' * b' + b' ^ 2)
          = (5 * a') ^ 2 - (5 * a') * (5 * b') + (5 * b') ^ 2 := by ring
        _ = 5 ^ (2 * 0 + 1) * 3 ^ 15 := hab
        _ = 5 * 3 ^ 15 := by norm_num
    omega
  | succ m ihm =>
    intro a b hab
    have hdvd : (5 : ℤ) ∣ a ^ 2 - a * b + b ^ 2 := by
      refine ⟨5 ^ (2 * m + 2) * 3 ^ 15, ?_⟩
      rw [hab]
      ring
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := eisenstein_mod_five a b hdvd
    have h25 : 25 * (a' ^ 2 - a' * b' + b' ^ 2) = 25 * (5 ^ (2 * m + 1) * 3 ^ 15) := by
      calc 25 * (a' ^ 2 - a' * b' + b' ^ 2)
          = (5 * a') ^ 2 - (5 * a') * (5 * b') + (5 * b') ^ 2 := by ring
        _ = 5 ^ (2 * (m + 1) + 1) * 3 ^ 15 := hab
        _ = 25 * (5 ^ (2 * m + 1) * 3 ^ 15) := by ring
    exact ihm a' b' (by linarith)

theorem solution : type_of% @ButsonHadamardMatrix.not_forall_odd_prime_mul_exists := by
  intro h
  obtain ⟨M, _, hpow, horth⟩ := h 3 5 Nat.prime_three (by omega) (by omega)
  have hM : ∀ i j, InZOmega (M i j) := fun i j => inZOmega_of_cube_eq_one (hpow i j)
  obtain ⟨a, b, hdet⟩ := inZOmega_det M hM
  have hdet_mul : M.det * star M.det = (15 : ℂ) ^ 15 := by
    have h1 := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul, Matrix.det_one,
      Fintype.card_fin, mul_one] at h1
    norm_num at h1 ⊢
    exact h1
  have hnorm : M.det * star M.det = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) := by
    rw [hdet]
    have hstar_a : star (a : ℂ) = (a : ℂ) := by simp
    have hstar_b : star (b : ℂ) = (b : ℂ) := by simp
    rw [star_add, star_mul, hstar_a, hstar_b, star_ω]
    calc ((a : ℂ) + (b : ℂ) * ω) * ((a : ℂ) + (-1 - ω) * (b : ℂ))
        = (a : ℂ) ^ 2 - (a : ℂ) * (b : ℂ) - (b : ℂ) ^ 2 * ω - (b : ℂ) ^ 2 * ω ^ 2 := by ring
      _ = (a : ℂ) ^ 2 - (a : ℂ) * (b : ℂ) - (b : ℂ) ^ 2 * ω - (b : ℂ) ^ 2 * (-1 - ω) := by rw [ω_sq]
      _ = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) := by push_cast; ring
  have heq : a ^ 2 - a * b + b ^ 2 = 5 ^ (2 * 7 + 1) * 3 ^ 15 := by
    apply (Int.cast_inj (α := ℂ)).mp
    rw [← hnorm, hdet_mul]
    norm_num
  exact no_eisenstein_odd_five_pow 7 a b heq

end Submission
