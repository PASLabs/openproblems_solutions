import FormalConjectures.Wikipedia.AlonSaksSeymourConjecture
namespace Submission

open SimpleGraph Finset AlonSaksSeymourConjecture

lemma graham_pollak_partition (n : ℕ) :
    IsBicliquePartition (completeGraph (Fin n)) (n - 1)
      (fun i => {⟨i.1, by omega⟩})
      (fun i => Finset.univ.filter (fun j : Fin n => i.1 < j.1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    simp [hu1] at hu2
  · intro u v
    simp only [completeGraph_eq_top, SimpleGraph.top_adj, InBiclique,
      Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro huv
      have hu := u.isLt
      have hv := v.isLt
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
      · exact ⟨⟨u.1, by omega⟩, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨⟨v.1, by omega⟩, Or.inr ⟨h, rfl⟩⟩
    · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · intro heq; subst heq; simp [h1] at h2
      · intro heq; subst heq; simp [h2] at h1
  · intro u v i j hi hj
    simp only [InBiclique, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi hj
    rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;>
    rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
    · rw [hi1] at hj1; exact Fin.ext (by simpa using congrArg Fin.val hj1)
    · exfalso; simp [hi1] at hj1; simp [hj2] at hi2; omega
    · exfalso; simp [hi2] at hj2; simp [hj1] at hi1; omega
    · rw [hi2] at hj2; exact Fin.ext (by simpa using congrArg Fin.val hj2)

lemma graham_pollak_upper (n : ℕ) :
    bicliquePartitionNumber (completeGraph (Fin n)) ≤ n - 1 :=
  Nat.sInf_le ⟨_, _, graham_pollak_partition n⟩

lemma graham_pollak_lower (n : ℕ) :
    n - 1 ≤ bicliquePartitionNumber (completeGraph (Fin n)) := by
  classical
  refine le_csInf ⟨n - 1, _, _, graham_pollak_partition n⟩ ?_
  rintro k ⟨A, B, hP⟩
  by_contra hk
  have hkn : k + 1 < n := by omega
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
    { toFun := fun x => Fin.cons (∑ v : Fin n, x v) (fun r => ∑ v ∈ A r, x v)
      map_add' := fun x y => by
        ext i
        refine Fin.cases ?_ (fun r => ?_) i
        · simp [Finset.sum_add_distrib]
        · simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i
        refine Fin.cases ?_ (fun r => ?_) i
        · simp [Finset.mul_sum]
        · simp [Finset.mul_sum] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin (k + 1) → ℝ) :=
      Submodule.finrank_le _
    simp only [Module.finrank_fin_fun] at h1 h2
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot] at hker_pos
    simp at hker_pos
  obtain ⟨x, hx_ker, hx_ne⟩ : ∃ x ∈ LinearMap.ker L, x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hker_ne (Submodule.eq_bot_iff _ |>.mpr h)
  have hx_L : L x = 0 := LinearMap.mem_ker.mp hx_ker
  have hx_sum : ∑ v : Fin n, x v = 0 := by
    have := congr_fun hx_L 0
    simpa [L] using this
  have hx_A : ∀ r : Fin k, ∑ v ∈ A r, x v = 0 := by
    intro r
    have := congr_fun hx_L r.succ
    simpa [L] using this
  have h_prod : (∑ u : Fin n, x u) * (∑ v : Fin n, x v) = 0 := by
    rw [hx_sum, zero_mul]
  have h_split : (∑ u : Fin n, x u) * (∑ v : Fin n, x v) =
      (∑ u : Fin n, x u * x u) +
      ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then x u * x v else 0 := by
    rw [Finset.sum_mul_sum]
    have h_eq : ∀ u v : Fin n, x u * x v =
        (if u = v then x u * x v else 0) + (if u ≠ v then x u * x v else 0) := by
      intro u v
      by_cases h : u = v <;> simp [h]
    calc ∑ u : Fin n, ∑ v : Fin n, x u * x v
        = ∑ u : Fin n, ∑ v : Fin n,
            ((if u = v then x u * x v else 0) + (if u ≠ v then x u * x v else 0)) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => h_eq u v
      _ = (∑ u : Fin n, ∑ v : Fin n, if u = v then x u * x v else 0) +
            ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then x u * x v else 0 := by
          simp only [Finset.sum_add_distrib]
      _ = (∑ u : Fin n, x u * x u) +
            ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then x u * x v else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          simp
  have h_off : ∑ u : Fin n, ∑ v : Fin n, (if u ≠ v then x u * x v else 0) =
      2 * ∑ r : Fin k, (∑ u ∈ A r, x u) * (∑ v ∈ B r, x v) := by
    have h_each : ∀ r : Fin k, 2 * ((∑ u ∈ A r, x u) * (∑ v ∈ B r, x v)) =
        ∑ u : Fin n, ∑ v : Fin n, if InBiclique (A r) (B r) u v then x u * x v else 0 := by
      intro r
      have h1 : (∑ u ∈ A r, x u) * (∑ v ∈ B r, x v) =
          ∑ u : Fin n, ∑ v : Fin n, if u ∈ A r ∧ v ∈ B r then x u * x v else 0 := by
        rw [Finset.sum_mul_sum]
        symm
        calc ∑ u : Fin n, ∑ v : Fin n, (if u ∈ A r ∧ v ∈ B r then x u * x v else 0)
            = ∑ u : Fin n, if u ∈ A r then ∑ v : Fin n, (if v ∈ B r then x u * x v else 0) else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu : u ∈ A r <;> simp [hu]
          _ = ∑ u ∈ A r, ∑ v ∈ B r, x u * x v := by
              simp [Finset.sum_ite_mem, Finset.univ_inter]
      have h2 : (∑ u ∈ A r, x u) * (∑ v ∈ B r, x v) =
          ∑ u : Fin n, ∑ v : Fin n, if u ∈ B r ∧ v ∈ A r then x u * x v else 0 := by
        rw [mul_comm, Finset.sum_mul_sum]
        symm
        calc ∑ u : Fin n, ∑ v : Fin n, (if u ∈ B r ∧ v ∈ A r then x u * x v else 0)
            = ∑ u : Fin n, if u ∈ B r then ∑ v : Fin n, (if v ∈ A r then x u * x v else 0) else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu : u ∈ B r <;> simp [hu]
          _ = ∑ u ∈ B r, ∑ v ∈ A r, x u * x v := by
              simp [Finset.sum_ite_mem, Finset.univ_inter]
      calc 2 * ((∑ u ∈ A r, x u) * (∑ v ∈ B r, x v))
          = (∑ u ∈ A r, x u) * (∑ v ∈ B r, x v) + (∑ u ∈ A r, x u) * (∑ v ∈ B r, x v) := two_mul _
        _ = (∑ u : Fin n, ∑ v : Fin n, if u ∈ A r ∧ v ∈ B r then x u * x v else 0) +
              (∑ u : Fin n, ∑ v : Fin n, if u ∈ B r ∧ v ∈ A r then x u * x v else 0) :=
            congrArg₂ (· + ·) h1 h2
        _ = ∑ u : Fin n, ∑ v : Fin n,
              ((if u ∈ A r ∧ v ∈ B r then x u * x v else 0) +
               (if u ∈ B r ∧ v ∈ A r then x u * x v else 0)) := by
            simp only [← Finset.sum_add_distrib]
        _ = ∑ u : Fin n, ∑ v : Fin n, if InBiclique (A r) (B r) u v then x u * x v else 0 := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            have hd := Finset.disjoint_left.mp (hP.disjoint r)
            by_cases h1u : u ∈ A r <;> by_cases h2u : u ∈ B r <;>
            by_cases h1v : v ∈ A r <;> by_cases h2v : v ∈ B r
            all_goals first
              | exact absurd h2u (hd h1u)
              | exact absurd h2v (hd h1v)
              | simp [InBiclique, h1u, h2u, h1v, h2v]
    symm
    rw [Finset.mul_sum]
    simp_rw [h_each]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · subst huv
      rw [if_neg (not_not.mpr rfl)]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hnot : ¬ InBiclique (A r) (B r) u u := by
        intro hmem
        have hadj : (completeGraph (Fin n)).Adj u u := (hP.adj_iff u u).mpr ⟨r, hmem⟩
        simp at hadj
      simp [hnot]
    · rw [if_pos huv]
      have hadj : (completeGraph (Fin n)).Adj u v := by simp [huv]
      obtain ⟨r₀, hr₀⟩ := (hP.adj_iff u v).mp hadj
      rw [Finset.sum_eq_single r₀]
      · simp [hr₀]
      · intro r _ hne
        have hnot : ¬ InBiclique (A r) (B r) u v := fun hmem => hne (hP.unique u v r r₀ hmem hr₀)
        simp [hnot]
      · intro h_abs
        exact absurd (Finset.mem_univ r₀) h_abs
  have h_rhs_zero : 2 * ∑ r : Fin k, (∑ u ∈ A r, x u) * (∑ v ∈ B r, x v) = 0 := by
    simp [hx_A]
  have h_sq_zero : ∑ u : Fin n, x u * x u = 0 := by
    linarith [h_prod, h_split, h_off, h_rhs_zero]
  have h_all_zero : ∀ u : Fin n, x u = 0 := by
    have h0 : ∀ u ∈ (Finset.univ : Finset (Fin n)), x u * x u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_self_nonneg (x u)).mp h_sq_zero
    intro u
    exact mul_self_eq_zero.mp (h0 u (Finset.mem_univ u))
  exact hx_ne (funext h_all_zero)

theorem solution : type_of% @AlonSaksSeymourConjecture.alon_saks_seymour_conjecture.variants.graham_pollak := by
  intro n
  exact le_antisymm (graham_pollak_upper n) (graham_pollak_lower n)

end Submission
