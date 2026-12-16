/-
Adapted from KitaKen1/microscopic-weighting-counterexample
https://github.com/KitaKen1/microscopic-weighting-counterexample
Original work: K. Kitamura.
Licensed under the Apache License, Version 2.0; see the LICENSE file in this repository.
Modified by PASLabs (2026): adapted to the Solve Open Problems statement and namespace.
-/
import FormalConjectures.Arxiv.«2607.05349».MicroscopicWeighting

namespace Submission

open Filter Matrix Set
open scoped Topology

/- Adapted from K. Kitamura, microscopic-weighting-counterexample
   (lean/MicroscopicWeightingCounterexampleFC.lean): eventual invertibility of the
   similarity matrix and the first-order limit argument. -/

theorem tcongr {α β : Type*} {l : Filter α} {l2 : Filter β} {f g : α → β}
    (h : Tendsto f l l2) (hfg : ∀ᶠ x in l, f x = g x) : Tendsto g l l2 := by
  intro s hs
  rw [Filter.mem_map]
  filter_upwards [Filter.mem_map.mp (h hs), hfg] with x hx he
  simpa [Set.mem_preimage, ← he] using hx

noncomputable def expMat {ι : Type*} (A : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  fun i j => Real.exp (-t * A i j)

theorem an_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y => ∑ i ∈ s, f i y) x :=
  Finset.analyticAt_fun_sum s hf

theorem an_prod {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y => ∏ i ∈ s, f i y) x :=
  Finset.analyticAt_fun_prod s hf

theorem det_an {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    AnalyticOnNhd ℝ (fun t => (expMat A t).det) Set.univ := by
  intro t _
  simp only [expMat, Matrix.det_apply]
  apply an_sum
  intro σ _
  have hprod : AnalyticAt ℝ (fun y => ∏ i, Real.exp (-y * A (σ i) i)) t := by
    apply an_prod
    intro i _
    have h1 : AnalyticAt ℝ (fun y : ℝ => -y * A (σ i) i) t := by fun_prop
    exact (analyticAt_rexp).comp h1
  try simp only [Units.smul_def, zsmul_eq_mul, smul_eq_mul]
  first
    | exact (analyticAt_const).fun_mul hprod
    | fun_prop

theorem ev_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hdiag : ∀ i, A i i = 0) (hpos : ∀ i j, i ≠ j → 0 < A i j) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (expMat A t).det := by
  have hmatrix : Tendsto (expMat A) atTop (𝓝 (1 : Matrix ι ι ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hij : i = j
    · subst j
      simp [expMat, hdiag]
    · change Tendsto (fun t : ℝ => Real.exp (-t * A i j)) atTop
          (𝓝 ((1 : Matrix ι ι ℝ) i j))
      rw [Matrix.one_apply, if_neg hij]
      have harg : Tendsto (fun t : ℝ => -t * A i j) atTop atBot := by
        have hbase : Tendsto (fun t : ℝ => (-A i j) * t) atTop atBot := by
          simpa only [id_eq] using tendsto_id.const_mul_atTop_of_neg
            (neg_lt_zero.mpr (hpos i j hij))
        have heq : (fun t : ℝ => -t * A i j) = fun t => (-A i j) * t := by
          funext t
          ring
        rw [heq]
        exact hbase
      exact Real.tendsto_exp_atBot.comp harg
  have hdetlim : Tendsto (fun t => (expMat A t).det) atTop (𝓝 (1 : ℝ)) := by
    have hc : Tendsto (fun M : Matrix ι ι ℝ => M.det) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_id.matrix_det).tendsto (1 : Matrix ι ι ℝ)
    exact hc.comp hmatrix
  have hne_atTop : ∀ᶠ t in atTop, (expMat A t).det ≠ 0 :=
    hdetlim.eventually_ne one_ne_zero
  have han := det_an A 0 (Set.mem_univ 0)
  rcases han.eventually_eq_zero_or_eventually_ne_zero with hlocal | hpunct
  · have hglobal : Set.EqOn (fun t => (expMat A t).det) 0 Set.univ :=
      (det_an A).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ 0) hlocal
    obtain ⟨t, ht⟩ := hne_atTop.exists
    exact (ht (hglobal (Set.mem_univ t))).elim
  · have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := by
      apply nhdsWithin_mono
      intro t ht
      simp only [Set.mem_Ioi] at ht
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using ne_of_gt ht
    exact (hpunct.filter_mono hfilter).mono fun _ ht => isUnit_iff_ne_zero.mpr ht

theorem exp_second :
    Tendsto (fun x : ℝ => (Real.exp x - 1 - x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
  have hsmall :
      (fun x : ℝ => Real.exp x - (1 + x + x ^ 2 / 2)) =o[𝓝 0] fun x => x ^ 2 := by
    simpa [Finset.sum_range_succ] using Real.exp_sub_sum_range_succ_isLittleO_pow 2
  have hzero : Tendsto
      (fun x : ℝ => (Real.exp x - (1 + x + x ^ 2 / 2)) / x ^ 2)
      (𝓝[≠] 0) (𝓝 0) :=
    hsmall.tendsto_div_nhds_zero.mono_left inf_le_left
  have hlim := hzero.add_const (1 / 2 : ℝ)
  rw [zero_add] at hlim
  apply tcongr hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [mem_compl_iff, mem_singleton_iff] at hx
  field_simp
  ring

theorem exp_neg_second (a : ℝ) :
    Tendsto (fun t : ℝ => (Real.exp (-t * a) - 1 + t * a) / t ^ 2)
      (𝓝[>] 0) (𝓝 (a ^ 2 / 2)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hmap : Tendsto (fun t : ℝ => -t * a) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h0 : Tendsto (fun t : ℝ => -t * a) (𝓝 0) (𝓝 0) := by
        simpa using (Filter.tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).neg.mul_const a
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [mem_compl_iff, mem_singleton_iff]
      exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt ht)) ha
  have hlim := (exp_second.comp hmap).const_mul (a ^ 2)
  have hlim2 : Tendsto (fun t : ℝ => (Real.exp (-t * a) - 1 + t * a) / t ^ 2)
      (𝓝[>] 0) (𝓝 (a ^ 2 * (1 / 2))) := by
    apply tcongr hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    dsimp only [Function.comp_apply]
    field_simp
    ring
  convert hlim2 using 1
  all_goals ring_nf

theorem first_tendsto (a : ℝ) :
    Tendsto (fun t : ℝ => (1 - Real.exp (-t * a)) / t) (𝓝[>] 0) (𝓝 a) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left inf_le_left
  have hprod : Tendsto (fun t : ℝ => t * ((Real.exp (-t * a) - 1 + t * a) / t ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul (exp_neg_second a)
  have hlim := (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => a) (𝓝[>] 0) (𝓝 a)).sub hprod
  simp only [sub_zero] at hlim
  apply tcongr hlim
  filter_upwards [self_mem_nhdsWithin] with t htpos
  have ht0 : t ≠ 0 := ne_of_gt htpos
  field_simp
  ring

theorem limit_gauging {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (g : ι → ℝ) (w : ℝ → ι → ℝ)
    (hw : Tendsto w (𝓝[>] 0) (𝓝 g))
    (hweight : ∀ᶠ t in 𝓝[>] 0, expMat A t *ᵥ w t = 1) :
    ∑ i, g i = 1 ∧ ∃ c, A *ᵥ g = Function.const ι c := by
  classical
  let i0 : ι := Classical.choice ‹Nonempty ι›
  have hwj (j : ι) : Tendsto (fun t => w t j) (𝓝[>] 0) (𝓝 (g j)) :=
    tendsto_pi_nhds.mp hw j
  have hcomp : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ r, (∑ j, Real.exp (-t * A r j) * w t j) = 1 := by
    filter_upwards [hweight] with t ht r
    exact congrFun ht r
  constructor
  · have hexp (j : ι) : Tendsto (fun t : ℝ => Real.exp (-t * A i0 j))
        (𝓝[>] 0) (𝓝 1) := by
      have harg : Tendsto (fun t : ℝ => -t * A i0 j) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ => -t * A i0 j) (𝓝 0) (𝓝 0) := by
          simpa using
            (Filter.tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).neg.mul_const (A i0 j)
        exact h0.mono_left nhdsWithin_le_nhds
      have hh := (Real.continuous_exp.tendsto 0).comp harg
      rw [Real.exp_zero] at hh
      exact hh
    have hlim : Tendsto (fun t => ∑ j, Real.exp (-t * A i0 j) * w t j)
        (𝓝[>] 0) (𝓝 (∑ j, g j)) := by
      refine tendsto_finset_sum Finset.univ fun j _ => ?_
      simpa using (hexp j).mul (hwj j)
    have hlimone : Tendsto (fun t => ∑ j, Real.exp (-t * A i0 j) * w t j)
        (𝓝[>] 0) (𝓝 1) := by
      apply tcongr tendsto_const_nhds
      filter_upwards [hcomp] with t ht
      exact (ht i0).symm
    exact tendsto_nhds_unique hlim hlimone
  · have hrowlim (i : ι) : Tendsto
        (fun t => ∑ j, (1 - Real.exp (-t * A i j)) / t * w t j)
        (𝓝[>] 0) (𝓝 ((A *ᵥ g) i)) := by
      change Tendsto _ _ (𝓝 (∑ j, A i j * g j))
      refine tendsto_finset_sum Finset.univ fun j _ => ?_
      exact (first_tendsto (A i j)).mul (hwj j)
    have hrow : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ r,
        (∑ j, (1 - Real.exp (-t * A r j)) / t * w t j) = ((∑ j, w t j) - 1) / t := by
      filter_upwards [hcomp, self_mem_nhdsWithin] with t hc ht r
      have ht0 : t ≠ 0 := ne_of_gt ht
      have hfactor :
          (∑ j, (1 - Real.exp (-t * A r j)) / t * w t j) =
            (∑ j, (1 - Real.exp (-t * A r j)) * w t j) / t := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        field_simp
      rw [hfactor]
      congr 1
      simp_rw [sub_mul, Finset.sum_sub_distrib, one_mul]
      rw [hc r]
    have hrows (i : ι) : (A *ᵥ g) i = (A *ᵥ g) i0 := by
      have hlim0 : Tendsto (fun t => ∑ j, (1 - Real.exp (-t * A i j)) / t * w t j)
          (𝓝[>] 0) (𝓝 ((A *ᵥ g) i0)) := by
        apply tcongr (hrowlim i0)
        filter_upwards [hrow] with t ht
        rw [ht i, ht i0]
      exact tendsto_nhds_unique (hrowlim i) hlim0
    exact ⟨(A *ᵥ g) i0, funext fun i => hrows i⟩

theorem main {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [MetricSpace X]
    (h : Arxiv.«2607.05349».HasMicroscopicWeighting X) :
    Arxiv.«2607.05349».HasFiniteConcentration (Arxiv.«2607.05349».distanceMatrix X) := by
  obtain ⟨w, hw⟩ := h
  set A := Arxiv.«2607.05349».distanceMatrix X with hA
  have hZ : ∀ t, Arxiv.«2607.05349».similarityMatrix X t = expMat A t := fun t => rfl
  have hunit : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (expMat A t).det :=
    ev_unit A (fun i => by simp [hA, Arxiv.«2607.05349».distanceMatrix])
      (fun i j hij => by
        simpa [hA, Arxiv.«2607.05349».distanceMatrix] using dist_pos.mpr hij)
  have hweight : ∀ᶠ t in 𝓝[>] (0:ℝ),
      expMat A t *ᵥ Arxiv.«2607.05349».weighting X t = 1 := by
    filter_upwards [hunit] with t ht
    simp only [Arxiv.«2607.05349».weighting, hZ, mulVec_mulVec, mul_nonsing_inv _ ht,
      one_mulVec]
  obtain ⟨hs, c, hc⟩ := limit_gauging A w (Arxiv.«2607.05349».weighting X) hw hweight
  exact ⟨w, c, hs, hc⟩


noncomputable def kmat {ι : Type*} (A : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  fun i j => (1 - Real.exp (-t * A i j)) / t

theorem weight_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (t : ℝ)
    (ht : t ≠ 0) (hK : IsUnit (kmat A t).det) (hZ : IsUnit (expMat A t).det)
    (hs : (∑ i, ((kmat A t)⁻¹ *ᵥ 1) i) - t ≠ 0) :
    (expMat A t)⁻¹ *ᵥ 1 =
      ((∑ i, ((kmat A t)⁻¹ *ᵥ 1) i) - t)⁻¹ • ((kmat A t)⁻¹ *ᵥ 1) := by
  set u := (kmat A t)⁻¹ *ᵥ 1 with hu
  set s := ∑ i, u i with hsdef
  have hKu : kmat A t *ᵥ u = 1 := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec]
  have hZv : expMat A t *ᵥ ((s - t)⁻¹ • u) = 1 := by
    funext i
    have hi := congrFun hKu i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply] at hi
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    have hE : ∀ j, Real.exp (-t * A i j) = 1 - t * kmat A t i j := by
      intro j
      simp only [kmat]
      field_simp
      ring
    have hexp : ∀ j, expMat A t i j = 1 - t * kmat A t i j := fun j => hE j
    simp_rw [hexp]
    have hcalc : ∑ j, (1 - t * kmat A t i j) * ((s - t)⁻¹ * u j) =
        (s - t)⁻¹ * (∑ j, u j - t * ∑ j, kmat A t i j * u j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hcalc, hi, ← hsdef]
    field_simp
  calc (expMat A t)⁻¹ *ᵥ 1 = (expMat A t)⁻¹ *ᵥ (expMat A t *ᵥ ((s - t)⁻¹ • u)) := by
        rw [hZv]
    _ = (s - t)⁻¹ • u := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hZ, one_mulVec]

theorem backward {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [MetricSpace X]
    (h : IsUnit (Arxiv.«2607.05349».distanceMatrix X).det)
    (hc : Arxiv.«2607.05349».HasFiniteConcentration (Arxiv.«2607.05349».distanceMatrix X)) :
    Arxiv.«2607.05349».HasMicroscopicWeighting X := by
  obtain ⟨g, c, hsum, hg⟩ := hc
  set A := Arxiv.«2607.05349».distanceMatrix X with hA
  have hZ : ∀ t, Arxiv.«2607.05349».similarityMatrix X t = expMat A t := fun t => rfl
  have hunit : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (expMat A t).det :=
    ev_unit A (fun i => by simp [hA, Arxiv.«2607.05349».distanceMatrix])
      (fun i j hij => by
        simpa [hA, Arxiv.«2607.05349».distanceMatrix] using dist_pos.mpr hij)
  have hKlim : Tendsto (kmat A) (𝓝[>] 0) (𝓝 A) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact first_tendsto (A i j)
  have hinvc : ContinuousAt Ring.inverse A.det := by
    have := NormedRing.inverse_continuousAt h.unit
    rwa [IsUnit.unit_spec] at this
  have hKinv : Tendsto (fun t => (kmat A t)⁻¹) (𝓝[>] 0) (𝓝 A⁻¹) :=
    (continuousAt_matrix_inv A hinvc).tendsto.comp hKlim
  have hmv : Continuous fun M : Matrix X X ℝ => M *ᵥ (1 : X → ℝ) :=
    continuous_id.matrix_mulVec continuous_const
  have hu : Tendsto (fun t => (kmat A t)⁻¹ *ᵥ (1 : X → ℝ)) (𝓝[>] 0) (𝓝 (A⁻¹ *ᵥ 1)) :=
    (hmv.tendsto _).comp hKinv
  have hsl : Tendsto (fun t => (∑ i, ((kmat A t)⁻¹ *ᵥ (1 : X → ℝ)) i) - t) (𝓝[>] 0)
      (𝓝 ((∑ i, (A⁻¹ *ᵥ (1 : X → ℝ)) i) - 0)) := by
    refine Tendsto.sub ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    exact tendsto_finset_sum _ fun i _ => tendsto_pi_nhds.mp hu i
  rw [sub_zero] at hsl
  -- g = c • A⁻¹ 1 and c * s0 = 1
  have hgc : g = c • (A⁻¹ *ᵥ (1 : X → ℝ)) := by
    have h1 : A⁻¹ *ᵥ (A *ᵥ g) = g := by
      rw [mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]
    rw [← h1, hg]
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm]
  set s0 := ∑ i, (A⁻¹ *ᵥ (1 : X → ℝ)) i with hs0
  have hcs : c * s0 = 1 := by
    rw [← hsum, hgc, hs0, Finset.mul_sum]
    simp
  have hs0ne : s0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcs
    exact zero_ne_one hcs
  have hcinv : s0⁻¹ = c := by
    field_simp
    linarith [hcs]
  refine ⟨g, ?_⟩
  have hlimv : Tendsto (fun t => ((∑ i, ((kmat A t)⁻¹ *ᵥ (1 : X → ℝ)) i) - t)⁻¹ •
      ((kmat A t)⁻¹ *ᵥ (1 : X → ℝ))) (𝓝[>] 0) (𝓝 (s0⁻¹ • (A⁻¹ *ᵥ (1 : X → ℝ)))) :=
    (hsl.inv₀ hs0ne).smul hu
  rw [hcinv, ← hgc] at hlimv
  apply tcongr hlimv
  have hdetK : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (kmat A t).det := by
    have hd : Tendsto (fun t => (kmat A t).det) (𝓝[>] 0) (𝓝 A.det) :=
      ((continuous_id.matrix_det).tendsto A).comp hKlim
    exact (hd.eventually_ne h.ne_zero).mono fun _ ht => isUnit_iff_ne_zero.mpr ht
  filter_upwards [hunit, hdetK, hsl.eventually_ne hs0ne, self_mem_nhdsWithin]
    with t h1 h2 h3 h4
  have ht0 : t ≠ 0 := ne_of_gt h4
  show _ = (expMat A t)⁻¹ *ᵥ 1
  rw [weight_eq A t ht0 h2 h1 h3]

theorem solution : type_of% @Arxiv.«2607.05349».hasMicroscopicWeighting_iff_of_isUnit := by
  intros
  rename_i h
  exact ⟨main, backward h⟩

end Submission
