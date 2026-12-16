import FATEH.«69»
namespace Submission
theorem jacInt : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h0 : P = ⊥
  · subst h0
    rw [eq_bot_iff]
    intro x hx
    have h := Ideal.mem_jacobson_bot.1 hx x
    rw [Ideal.mem_bot]
    by_contra hne
    have hpos : 0 < x * x := mul_self_pos.2 hne
    rcases Int.isUnit_iff.1 h with h | h <;> omega
  · have : P.IsMaximal := hP.isMaximal h0
    exact Ideal.jacobson_eq_self_of_isMaximal
theorem solution : type_of% @int_adjoin_range_ne_top := by
  intro K _ _ n x h
  haveI : Algebra.FiniteType ℤ K := ⟨⟨(Set.finite_range x).toFinset, by simpa using h⟩⟩
  haveI := jacInt
  haveI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have h2 : IsIntegral ℤ (algebraMap ℚ K (1 / 2)) := Algebra.IsIntegral.isIntegral _
  rw [isIntegral_algebraMap_iff (algebraMap ℚ K).injective] at h2
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  have h3 : (m : ℚ) = 1 / 2 := by simpa using hm
  have h4 : (2 * m : ℚ) = 1 := by rw [h3]; norm_num
  have h5 : 2 * m = 1 := by exact_mod_cast h4
  omega
end Submission
