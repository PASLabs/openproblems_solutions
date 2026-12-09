import FormalConjectures.ErdosProblems.«999»
namespace Submission

open MeasureTheory Filter

theorem solution : type_of% @Erdos999.erdos_999.variants.easy_direction := by
  intro f hf h hsum
  -- sets on the unit circle
  let F : ℕ → Set UnitAddCircle := fun q =>
    ⋃ a ∈ Finset.filter (fun a => q.Coprime a) (Finset.range q),
      Metric.closedBall ((((a : ℝ) / q : ℝ)) : UnitAddCircle) (f q / q)
  have hF : ∀ q, volume (F q) ≤ ENNReal.ofReal (2 * ((Nat.totient q : ℝ) * f q / q)) := by
    intro q
    refine (measure_biUnion_finset_le _ _).trans ?_
    have : ∀ a ∈ Finset.filter (fun a => q.Coprime a) (Finset.range q),
        volume (Metric.closedBall ((((a : ℝ) / q : ℝ)) : UnitAddCircle) (f q / q))
          ≤ ENNReal.ofReal (2 * (f q / q)) := by
      intro a _
      rw [AddCircle.volume_closedBall]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← Nat.totient_eq_card_coprime]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq; congr 1; ring
  have hfin : (tsum fun q => volume (F q)) ≠ ⊤ := by
    have hnn : ∀ q, 0 ≤ 2 * ((Nat.totient q : ℝ) * f q / q) := fun q => by
      have := hf q; positivity
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hF)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsum.mul_left 2)]
    exact ENNReal.ofReal_ne_top
  have hBC := ae_eventually_notMem hfin
  have h1 : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0:ℝ) (0 + 1))),
      ∀ᶠ q in atTop, ((x : ℝ) : UnitAddCircle) ∉ F q :=
    (UnitAddCircle.measurePreserving_mk 0).quasiMeasurePreserving.ae hBC
  have h2 : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0:ℝ) (0 + 1))), Erdos999.IsApproximable f x :=
    ae_restrict_of_ae h
  have hne : (volume.restrict (Set.Ioc (0:ℝ) (0 + 1))) ≠ 0 := by
    intro h0
    have := congrArg (fun μ : Measure ℝ => μ Set.univ) h0
    simp at this
  have := ae_neBot.mpr hne
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx1
  apply hx2
  refine (Set.finite_lt_nat N).subset ?_
  rintro q ⟨hq, p, hpq, hlt⟩
  simp only [Set.mem_ofPred_eq]
  by_contra hNq
  apply hN q (not_lt.mp hNq)
  -- membership in F q
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  set a := (p % (q:ℤ)).toNat with ha
  have hpos : 0 ≤ p % (q:ℤ) := Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt hq)
  have hltq : p % (q:ℤ) < q := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
  have haz : (a : ℤ) = p % (q:ℤ) := Int.toNat_of_nonneg hpos
  simp only [F, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
  refine ⟨a, ⟨by omega, ?_⟩, ?_⟩
  · have : Int.gcd (p % (q:ℤ)) q = 1 := by
      rw [Int.gcd_emod]; exact hpq
    rw [← haz] at this
    rw [Nat.coprime_comm]; exact_mod_cast this
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have hk : (x - (a:ℝ) / q) = (x - p / q) + ((p / (q:ℤ) : ℤ) : ℝ) := by
      have := Int.emod_add_mul_ediv p q
      have h3 : (p : ℝ) = ((p % (q:ℤ) : ℤ) : ℝ) + q * ((p / (q:ℤ) : ℤ) : ℝ) := by
        exact_mod_cast this.symm
      rw [← haz] at h3
      push_cast at h3
      field_simp
      rw [h3]; ring
    rw [← QuotientAddGroup.mk_sub, hk, QuotientAddGroup.mk_add]
    have hz : (((p / (q:ℤ) : ℤ) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨p / q, by simp⟩
    rw [hz, add_zero]
    refine (QuotientAddGroup.norm_mk_le_norm).trans ?_
    rw [Real.norm_eq_abs]; exact hlt.le

end Submission
