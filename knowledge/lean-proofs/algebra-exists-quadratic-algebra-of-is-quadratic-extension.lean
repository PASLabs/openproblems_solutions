import FormalConjectures.Wikipedia.WallSunSun
namespace Submission
theorem solution : type_of% @Algebra.exists_quadraticAlgebra_of_isQuadraticExtension := by
  intro K L _ _ _ _
  have hf : Module.finrank K L = 2 := Algebra.IsQuadraticExtension.finrank_eq_two K L
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  obtain ⟨x, hx⟩ : ∃ x : L, ∀ c : K, algebraMap K L c ≠ x := by
    by_contra hcon
    push Not at hcon
    have h1 : Module.finrank K L ≤ 1 := by
      apply finrank_le_one (1 : L)
      intro w
      obtain ⟨c, hc⟩ := hcon w
      exact ⟨c, by rw [Algebra.smul_def, mul_one, hc]⟩
    omega
  have key : ∀ u v : K, algebraMap K L u + algebraMap K L v * x = 0 → u = 0 ∧ v = 0 := by
    intro u v h
    have hv : v = 0 := by
      by_contra hv
      apply hx (-u / v)
      have hv2 : algebraMap K L v ≠ 0 := by simpa using hv
      rw [map_div₀, map_neg, div_eq_iff hv2]
      linear_combination -h
    subst hv
    simpa using h
  have hdep : ¬ LinearIndependent K ![(1 : L), x, x * x] := by
    intro h
    have := h.fintype_card_le_finrank
    rw [hf, Fintype.card_fin] at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hg, i, hi⟩ := hdep
  replace hg : algebraMap K L (g 0) + algebraMap K L (g 1) * x
      + algebraMap K L (g 2) * (x * x) = 0 := by
    simpa [Fin.sum_univ_three, Algebra.smul_def] using hg
  have h2 : g 2 ≠ 0 := by
    intro h2
    rw [h2, map_zero, zero_mul, add_zero] at hg
    obtain ⟨h0, h1⟩ := key _ _ hg
    fin_cases i
    · exact hi h0
    · exact hi h1
    · exact hi h2
  have h2L : algebraMap K L (g 2) ≠ 0 := by simpa using h2
  refine ⟨-g 0 / g 2, -g 1 / g 2, ?_⟩
  have hsq : x * x = (-g 0 / g 2) • (1 : L) + (-g 1 / g 2) • x := by
    simp only [Algebra.smul_def, mul_one, map_div₀, map_neg]
    field_simp
    linear_combination hg
  let F := QuadraticAlgebra.lift (R := K) (A := L) ⟨x, hsq⟩
  have hF : ∀ z, F z = algebraMap K L z.re + algebraMap K L z.im * x := by
    intro z
    simp [F, Algebra.smul_def]
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [hF] at hz
    obtain ⟨h0, h1⟩ := key _ _ hz
    exact QuadraticAlgebra.ext h0 h1
  have hfr : Module.finrank K (QuadraticAlgebra K (-g 0 / g 2) (-g 1 / g 2)) = Module.finrank K L := by
    rw [hf]; exact QuadraticAlgebra.finrank_eq_two _ _
  have hsurj : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F.toLinearMap) hfr).1 hinj
  exact ⟨(AlgEquiv.ofBijective F ⟨hinj, hsurj⟩).symm⟩
end Submission
