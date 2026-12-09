import FormalConjectures.Wikipedia.ButsonHadamardMatrix

namespace Submission

open Polynomial

theorem solution : type_of% @ButsonHadamardMatrix.butson_prime_divisibility := by
  intro p n hp hn hex
  classical
  obtain ⟨M, hk, hroot, hHH⟩ := hex
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.ne_zero
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have horth : ∑ j, M i0 j * star (M i1 j) = 0 := by
    have h := congrFun (congrFun hHH i0) i1
    rw [Matrix.mul_apply] at h
    simpa [Matrix.conjTranspose_apply, Matrix.one_apply_ne hne] using h
  have hz : ∀ j, (M i0 j * star (M i1 j)) ^ p = 1 := by
    intro j
    rw [mul_pow, ← star_pow, hroot, hroot, star_one, one_mul]
  choose e he using fun j => hζ.eq_pow_of_pow_eq_one (hz j)
  let Q : ℤ[X] := ∑ j, X ^ (e j)
  have hQ : aeval ζ Q = 0 := by
    simp only [Q, map_sum, map_pow, aeval_X]
    rw [← horth]
    exact Finset.sum_congr rfl fun j _ => (he j).2
  have hdvd : minpoly ℤ ζ ∣ Q := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.pos) hQ
  rw [← cyclotomic_eq_minpoly hζ hp.pos] at hdvd
  obtain ⟨R, hR⟩ := hdvd
  have h1 := congrArg (evalRingHom (1 : ℤ)) hR
  simp only [coe_evalRingHom, Q, eval_finset_sum, eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, eval_mul, eval_one_cyclotomic_prime, nsmul_eq_mul, mul_one] at h1
  have : (p : ℤ) ∣ (n : ℤ) := ⟨_, h1⟩
  exact_mod_cast this

end Submission
