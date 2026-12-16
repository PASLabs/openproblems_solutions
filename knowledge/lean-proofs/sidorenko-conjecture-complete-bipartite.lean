import FormalConjectures.Wikipedia.SidorenkoConjecture
namespace Submission

open Finset SimpleGraph

private lemma card_edgeFinset_completeBipartiteGraph (s t : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin s) (Fin t)).Adj] :
    (completeBipartiteGraph (Fin s) (Fin t)).edgeFinset.card = s * t := by
  have hdeg_left : ∀ i : Fin s,
      (completeBipartiteGraph (Fin s) (Fin t)).degree (Sum.inl i) = t := by
    intro i
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    rw [show (Finset.univ.filter
        fun w => (completeBipartiteGraph (Fin s) (Fin t)).Adj (Sum.inl i) w)
        = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ from ?_]
    · simp
    · ext w
      cases w with
      | inl k => simp [completeBipartiteGraph]
      | inr k => simp [completeBipartiteGraph]
  have hdeg_right : ∀ j : Fin t,
      (completeBipartiteGraph (Fin s) (Fin t)).degree (Sum.inr j) = s := by
    intro j
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    rw [show (Finset.univ.filter
        fun w => (completeBipartiteGraph (Fin s) (Fin t)).Adj (Sum.inr j) w)
        = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ from ?_]
    · simp
    · ext w
      cases w with
      | inl k => simp [completeBipartiteGraph]
      | inr k => simp [completeBipartiteGraph]
  have hsum : ∑ v : Fin s ⊕ Fin t,
      (completeBipartiteGraph (Fin s) (Fin t)).degree v = 2 * (s * t) := by
    rw [Fintype.sum_sum_type]
    simp only [hdeg_left, hdeg_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  have h := (completeBipartiteGraph (Fin s) (Fin t)).sum_degrees_eq_twice_card_edges
  rw [hsum] at h
  omega

private def commonAdj {s : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (u : Fin s → W) : Finset W :=
  Finset.univ.filter (fun v => ∀ i : Fin s, G.Adj (u i) v)

private lemma homCount_completeBipartiteGraph (s t : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin s) (Fin t)).Adj]
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homCount (completeBipartiteGraph (Fin s) (Fin t)) G =
      ∑ u : Fin s → W, (commonAdj G u).card ^ t := by
  unfold homCount
  have hEquiv : (completeBipartiteGraph (Fin s) (Fin t) →g G) ≃
      Σ u : Fin s → W, (Fin t → {v : W // v ∈ commonAdj G u}) := by
    refine
      { toFun := fun f => ⟨fun i => f (Sum.inl i), fun j => ⟨f (Sum.inr j), ?_⟩⟩
        invFun := fun x =>
          { toFun := fun v =>
              match v with
              | Sum.inl i => x.1 i
              | Sum.inr j => (x.2 j).val
            map_rel' := ?_ }
        left_inv := ?_
        right_inv := ?_ }
    · simp only [commonAdj, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      exact f.map_adj (by simp [completeBipartiteGraph])
    · rintro a b hab
      obtain ⟨u, g⟩ := x
      cases a with
      | inl i =>
        cases b with
        | inl k => simp [completeBipartiteGraph] at hab
        | inr j =>
          have hj := (g j).property
          simp only [commonAdj, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact hj i
      | inr j =>
        cases b with
        | inl i =>
          have hj := (g j).property
          simp only [commonAdj, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact (hj i).symm
        | inr k => simp [completeBipartiteGraph] at hab
    · intro f
      ext v
      cases v with
      | inl i => rfl
      | inr j => rfl
    · rintro ⟨u, g⟩
      rfl
  rw [Fintype.card_congr hEquiv, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

private lemma sum_commonAdj_card_eq_sum_degree_pow (s : ℕ)
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    ∑ u : Fin s → W, (commonAdj G u).card = ∑ v : W, G.degree v ^ s := by
  calc ∑ u : Fin s → W, (commonAdj G u).card
      = ∑ u : Fin s → W, ∑ v : W, (if ∀ i : Fin s, G.Adj (u i) v then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [commonAdj, Finset.card_filter]
    _ = ∑ v : W, ∑ u : Fin s → W, (if ∀ i : Fin s, G.Adj (u i) v then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ v : W, Fintype.card {u : Fin s → W // ∀ i : Fin s, G.Adj (u i) v} := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Fintype.card_subtype, Finset.card_filter]
    _ = ∑ v : W, Fintype.card (Fin s → {w : W // w ∈ G.neighborFinset v}) := by
        apply Finset.sum_congr rfl
        intro v _
        refine Fintype.card_congr ?_
        refine
          { toFun := fun u i => ⟨u.1 i, by rw [mem_neighborFinset]; exact (u.2 i).symm⟩
            invFun := fun g =>
              ⟨fun i => (g i).1, fun i => by
                have h := (g i).2
                rw [mem_neighborFinset] at h
                exact h.symm⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
    _ = ∑ v : W, G.degree v ^ s := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Fintype.card_fun, Fintype.card_coe, card_neighborFinset_eq_degree, Fintype.card_fin]

theorem solution : type_of% @SidorenkoConjecture.sidorenko_conjecture.variants.complete_bipartite := by
  intro s t _ W _ _ _ G _
  rw [card_edgeFinset_completeBipartiteGraph]
  set N : ℕ := Fintype.card W with hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
  have hLbase : homDensity (completeGraph (Fin 2)) G =
      (∑ v : W, (G.degree v : ℝ)) / (N : ℝ) ^ 2 := by
    unfold homDensity
    rw [SidorenkoConjecture.homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset,
      ← G.sum_degrees_eq_twice_card_edges]
    simp only [Fintype.card_fin, ← hN]
    push_cast
    ring
  have hR : homDensity (completeBipartiteGraph (Fin s) (Fin t)) G =
      (∑ u : Fin s → W, ((commonAdj G u).card : ℝ) ^ t) / (N : ℝ) ^ (s + t) := by
    unfold homDensity
    rw [homCount_completeBipartiteGraph]
    have hcardV : Fintype.card (Fin s ⊕ Fin t) = s + t := by simp
    rw [hcardV, ← hN]
    push_cast
    rfl
  rw [hLbase, hR, div_pow]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp only [zero_mul, pow_zero, zero_add]
    have hcomm : ∀ u : Fin 0 → W, (commonAdj G u).card = N := by
      intro u
      have hu : commonAdj G u = Finset.univ := by
        ext v
        simp [commonAdj]
      rw [hu, Finset.card_univ, ← hN]
    simp only [hcomm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      pow_zero, one_smul]
    rw [div_self (pow_ne_zero t hNpos.ne')]
    norm_num
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [mul_zero, pow_zero, add_zero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← hN,
      nsmul_eq_mul, mul_one, Nat.cast_pow]
    rw [div_self (pow_ne_zero s hNpos.ne')]
    norm_num
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  set D : ℝ := ∑ v : W, (G.degree v : ℝ)
  set S : ℝ := ∑ v : W, (G.degree v : ℝ) ^ (s' + 1)
  set M : ℝ := ∑ u : Fin (s' + 1) → W, ((commonAdj G u).card : ℝ) ^ (t' + 1)
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hdouble : ∑ u : Fin (s' + 1) → W, ((commonAdj G u).card : ℝ) = S := by
    have hnat := sum_commonAdj_card_eq_sum_degree_pow (s' + 1) G
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    exact hcast
  have hj1 := pow_sum_div_card_le_sum_pow
    (s := (Finset.univ : Finset (Fin (s' + 1) → W)))
    (f := fun u => ((commonAdj G u).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) t'
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← hN, Nat.cast_pow,
    hdouble, div_le_iff₀ (by positivity : (0 : ℝ) < ((N : ℝ) ^ (s' + 1)) ^ t')] at hj1
  have hj2 := pow_sum_div_card_le_sum_pow
    (s := (Finset.univ : Finset W))
    (f := fun v => (G.degree v : ℝ)) (fun _ _ => Nat.cast_nonneg _) s'
  rw [Finset.card_univ, ← hN,
    div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ s')] at hj2
  have hj2_pow : (D ^ (s' + 1)) ^ (t' + 1) ≤ (S * (N : ℝ) ^ s') ^ (t' + 1) :=
    pow_le_pow_left₀ (pow_nonneg hD_nonneg _) hj2 (t' + 1)
  have hmain : D ^ ((s' + 1) * (t' + 1)) * (N : ℝ) ^ ((s' + 1) + (t' + 1)) ≤
      M * ((N : ℝ) ^ 2) ^ ((s' + 1) * (t' + 1)) := by
    calc D ^ ((s' + 1) * (t' + 1)) * (N : ℝ) ^ ((s' + 1) + (t' + 1))
        = (D ^ (s' + 1)) ^ (t' + 1) * (N : ℝ) ^ ((s' + 1) + (t' + 1)) := by rw [pow_mul]
      _ ≤ (S * (N : ℝ) ^ s') ^ (t' + 1) * (N : ℝ) ^ ((s' + 1) + (t' + 1)) :=
          mul_le_mul_of_nonneg_right hj2_pow (by positivity)
      _ = S ^ (t' + 1) * (N : ℝ) ^ (s' * (t' + 1)) * (N : ℝ) ^ ((s' + 1) + (t' + 1)) := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (M * ((N : ℝ) ^ (s' + 1)) ^ t') * (N : ℝ) ^ (s' * (t' + 1)) *
            (N : ℝ) ^ ((s' + 1) + (t' + 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hj1 (by positivity)) (by positivity)
      _ = M * ((N : ℝ) ^ 2) ^ ((s' + 1) * (t' + 1)) := by
          rw [← pow_mul, mul_assoc M, ← pow_add, mul_assoc M, ← pow_add, ← pow_mul,
            show (s' + 1) * t' + s' * (t' + 1) + ((s' + 1) + (t' + 1)) =
              2 * ((s' + 1) * (t' + 1)) by ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact hmain

end Submission
