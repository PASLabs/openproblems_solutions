/-
Adapted from plby/lean-proofs, Erdos466.lean
https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos466.lean
Original work: formalised by Codex and GPT-5.6 Sol; (c) 2026 The Formal Conjectures Authors; construction by Ronald Graham.
Licensed under the Apache License, Version 2.0; see the LICENSE file in this repository.
Modified by PASLabs (2026): adapted to the Solve Open Problems statement and namespace.
-/
import FormalConjectures.ErdosProblems.«466»

namespace Submission

/- Ported from plby/lean-proofs ErdosProblems/Erdos466.lean (parabola construction
   P m = (2^m, 4^m), after R. L. Graham), plus a bridge to the site definition of N. -/

open Filter Metric Set

abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma dtni_nonneg (x : ℝ) : 0 ≤ distToNearestInt x := by
  exact abs_nonneg _

lemma dtni_le (x : ℝ) (z : ℤ) : distToNearestInt x ≤ |x - (z : ℝ)| := by
  exact round_le x z

lemma dtni_le_self {x : ℝ} (hx : 0 ≤ x) : distToNearestInt x ≤ x := by
  simpa [abs_of_nonneg hx] using dtni_le x 0

lemma dtni_gt_of_between {x δ : ℝ} (a : ℤ)
    (hleft : (a : ℝ) + δ < x) (hright : x < (a : ℝ) + 1 - δ) :
    δ < distToNearestInt x := by
  rw [distToNearestInt]
  let z : ℤ := round x
  have hz : z ≤ a ∨ a + 1 ≤ z := by omega
  rcases hz with hza | haz
  · have hzaQ : (z : ℝ) ≤ (a : ℝ) := by exact_mod_cast hza
    calc
      δ < x - (z : ℝ) := by linarith
      _ ≤ |x - (z : ℝ)| := le_abs_self _
  · have hazQ : (a : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast haz
    calc
      δ < -(x - (z : ℝ)) := by linarith
      _ ≤ |x - (z : ℝ)| := neg_le_abs _

lemma sqrt_sq_add_away (a : ℤ) (r : ℝ) (ha : 1 ≤ a)
    (hlo : (3 / 10 : ℝ) * a ≤ r) (hhi : r ≤ (9 / 5 : ℝ) * a) :
    (1 / 10 : ℝ) < distToNearestInt (Real.sqrt ((a : ℝ) ^ 2 + r)) := by
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hr : 0 ≤ r := by nlinarith
  have hbase : 0 ≤ (a : ℝ) ^ 2 + r := by positivity
  have hs0 : 0 ≤ Real.sqrt ((a : ℝ) ^ 2 + r) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt ((a : ℝ) ^ 2 + r) ^ 2 = (a : ℝ) ^ 2 + r :=
    Real.sq_sqrt hbase
  apply dtni_gt_of_between a
  · nlinarith
  · nlinarith

def gPt (m : ℕ) : Plane := !₂[(2 : ℝ) ^ m, (4 : ℝ) ^ m]

@[simp] lemma gPt_zero (m : ℕ) : gPt m 0 = (2 : ℝ) ^ m := by
  simp [gPt]

@[simp] lemma gPt_one (m : ℕ) : gPt m 1 = (4 : ℝ) ^ m := by
  simp [gPt]

lemma gPt_injective : Function.Injective gPt := by
  intro i j hij
  have hcoord := congrArg (fun p : Plane ↦ p 0) hij
  simpa using (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hcoord

lemma gPt_dist {i j : ℕ} :
    dist (gPt i) (gPt j) =
      Real.sqrt ((((4 : ℤ) ^ j - (4 : ℤ) ^ i : ℤ) : ℝ) ^ 2 +
        ((2 : ℝ) ^ j - (2 : ℝ) ^ i) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, gPt_zero, gPt_one, Real.dist_eq]
  rw [sq_abs, sq_abs]
  norm_num
  ring_nf

lemma gPt_away {i j : ℕ} (hij : i < j) :
    (1 / 10 : ℝ) < distToNearestInt (dist (gPt i) (gPt j)) := by
  let a : ℤ := (4 : ℤ) ^ j - (4 : ℤ) ^ i
  let u : ℝ := (2 : ℝ) ^ i
  let v : ℝ := (2 : ℝ) ^ j
  have hp4 : (4 : ℤ) ^ i < (4 : ℤ) ^ j :=
    (pow_right_strictMono₀ (by norm_num : (1 : ℤ) < 4)) hij
  have ha : 1 ≤ a := by
    dsimp [a]
    omega
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have huv : 2 * u ≤ v := by
    dsimp [u, v]
    calc
      2 * (2 : ℝ) ^ i = (2 : ℝ) ^ (i + 1) := by rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ j :=
        (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).monotone
          (Nat.succ_le_iff.2 hij)
  have hpow (k : ℕ) : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    calc
      (4 : ℝ) ^ k = ((2 : ℝ) ^ 2) ^ k := by norm_num
      _ = (2 : ℝ) ^ (2 * k) := by rw [pow_mul]
      _ = (2 : ℝ) ^ (k * 2) := by rw [mul_comm]
      _ = ((2 : ℝ) ^ k) ^ 2 := by rw [pow_mul]
  have ha_real : (a : ℝ) = v ^ 2 - u ^ 2 := by
    dsimp [a, u, v]
    push_cast
    rw [hpow, hpow]
  have hdiff : 0 ≤ v - u := by linarith
  have hlinear : 0 ≤ 7 * v - 13 * u := by linarith
  rw [gPt_dist]
  change (1 / 10 : ℝ) < distToNearestInt (Real.sqrt ((a : ℝ) ^ 2 + (v - u) ^ 2))
  apply sqrt_sq_add_away a ((v - u) ^ 2) ha
  · rw [ha_real]
    nlinarith [mul_nonneg hdiff hlinear]
  · rw [ha_real]
    have hprod : 0 ≤ u * (v - u) := mul_nonneg hu0 hdiff
    nlinarith

lemma gPt_mem_closedBall {m n : ℕ} (hmn : m < n) :
    gPt m ∈ closedBall (gPt 0) (2 * (4 : ℝ) ^ n) := by
  have hm4 : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ n :=
    (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 4)).monotone hmn.le
  have h24 : (2 : ℝ) ^ m ≤ (4 : ℝ) ^ m := by
    gcongr
    norm_num
  have h2m0 : 0 ≤ (2 : ℝ) ^ m := by positivity
  have h4m0 : 0 ≤ (4 : ℝ) ^ m := by positivity
  have h4n0 : 0 ≤ (4 : ℝ) ^ n := by positivity
  have h2m1 : 1 ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have h4m1 : 1 ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have h2sq : ((2 : ℝ) ^ m - 1) ^ 2 ≤ ((4 : ℝ) ^ n) ^ 2 := by
    have hleft : 0 ≤ (4 : ℝ) ^ n - ((2 : ℝ) ^ m - 1) := by linarith
    have hright : 0 ≤ (4 : ℝ) ^ n + ((2 : ℝ) ^ m - 1) := by linarith
    nlinarith [mul_nonneg hleft hright]
  have h4sq : ((4 : ℝ) ^ m - 1) ^ 2 ≤ ((4 : ℝ) ^ n) ^ 2 := by
    have hleft : 0 ≤ (4 : ℝ) ^ n - ((4 : ℝ) ^ m - 1) := by linarith
    have hright : 0 ≤ (4 : ℝ) ^ n + ((4 : ℝ) ^ m - 1) := by linarith
    nlinarith [mul_nonneg hleft hright]
  rw [mem_closedBall, gPt_dist]
  norm_num
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith

def Realizable (X δ : ℝ) (n : ℕ) : Prop :=
  ∃ (c : Plane) (P : Fin n → Plane), Function.Injective P ∧
    (∀ i, P i ∈ closedBall c X) ∧
    ∀ i j, i ≠ j → δ ≤ distToNearestInt (dist (P i) (P j))

def admissibleSizes (X δ : ℝ) : Set ℕ := {n | Realizable X δ n}

noncomputable def NP (X δ : ℝ) : ℕ := sSup (admissibleSizes X δ)

lemma zero_realizable (X δ : ℝ) : Realizable X δ 0 := by
  refine ⟨0, (fun i ↦ i.elim0), ?_, ?_, ?_⟩
  · intro i
    exact i.elim0
  · intro i
    exact i.elim0
  · intro i
    exact i.elim0

lemma admissibleSizes_nonempty (X δ : ℝ) : (admissibleSizes X δ).Nonempty := by
  exact ⟨0, zero_realizable X δ⟩

lemma admissibleSizes_bddAbove (X : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    BddAbove (admissibleSizes X δ) := by
  obtain ⟨t, _htsub, htfin, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : Plane) X)
      (by positivity : 0 < δ / 3)
  let _ : Fintype t := htfin.fintype
  refine ⟨Fintype.card t, ?_⟩
  intro n hn
  rcases hn with ⟨c, P, hPinj, hPmem, hsep⟩
  have htranslated (i : Fin n) : P i - c ∈ closedBall (0 : Plane) X := by
    rw [mem_closedBall]
    simpa [dist_eq_norm] using hPmem i
  have hchoice (i : Fin n) : ∃ y ∈ t, dist (P i - c) y < δ / 3 := by
    rcases Set.mem_iUnion.mp (hcover (htranslated i)) with ⟨y, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨hyt, hyball⟩
    exact ⟨y, hyt, hyball⟩
  choose f hfmem hfclose using hchoice
  let g : Fin n → t := fun i ↦ ⟨f i, hfmem i⟩
  have hginj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hfij : f i = f j := congrArg Subtype.val hij
    have hdistlt : dist (P i) (P j) < δ := by
      calc
        dist (P i) (P j) = dist (P i - c) (P j - c) := by rw [dist_sub_right]
        _ ≤ dist (P i - c) (f i) + dist (f i) (P j - c) := dist_triangle ..
        _ < δ / 3 + δ / 3 := by
          apply add_lt_add (hfclose i)
          rw [dist_comm, hfij]
          exact hfclose j
        _ < δ := by linarith
    have hdistge : δ ≤ dist (P i) (P j) :=
      (hsep i j hne).trans (dtni_le_self dist_nonneg)
    exact (not_lt_of_ge hdistge) hdistlt
  simpa using Fintype.card_le_of_injective g hginj

lemma realizable_le_N {X δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : Realizable X δ n) :
    n ≤ NP X δ := by
  exact le_csSup (admissibleSizes_bddAbove X hδ) hn

lemma N_realizable (X : ℝ) {δ : ℝ} (hδ : 0 < δ) : Realizable X δ (NP X δ) := by
  exact Nat.sSup_mem (admissibleSizes_nonempty X δ) (admissibleSizes_bddAbove X hδ)

lemma Realizable.mono_radius {X Y δ : ℝ} {n : ℕ} (h : Realizable X δ n) (hXY : X ≤ Y) :
    Realizable Y δ n := by
  rcases h with ⟨c, P, hPinj, hPmem, hsep⟩
  exact ⟨c, P, hPinj, fun i ↦ closedBall_subset_closedBall hXY (hPmem i), hsep⟩

lemma gRealizable (n : ℕ) :
    Realizable (2 * (4 : ℝ) ^ n) (1 / 10 : ℝ) n := by
  let P : Fin n → Plane := fun i ↦ gPt i
  refine ⟨gPt 0, P, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (gPt_injective hij)
  · intro i
    exact gPt_mem_closedBall i.isLt
  · intro i j hij
    have hv : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    rcases lt_or_gt_of_ne hv with hijv | hjiv
    · exact (gPt_away hijv).le
    · simpa [dist_comm] using (gPt_away hjiv).le

lemma gLowerBound (n : ℕ) :
    n ≤ NP (2 * (4 : ℝ) ^ n) (1 / 10 : ℝ) := by
  exact realizable_le_N (by norm_num) (gRealizable n)

lemma gLowerBound_of_radius {X : ℝ} (n : ℕ) (hX : 2 * (4 : ℝ) ^ n ≤ X) :
    n ≤ NP X (1 / 10 : ℝ) := by
  exact realizable_le_N (by norm_num) ((gRealizable n).mono_radius hX)

theorem siteN_eq (X δ : ℝ) : Erdos466.N X δ = NP X δ := by
  unfold Erdos466.N NP admissibleSizes
  congr 1
  ext n
  constructor
  · rintro ⟨c, P, hcard, hsub, hpw⟩
    subst hcard
    refine ⟨c, fun i => (P.equivFin.symm i).1, ?_, ?_, ?_⟩
    · intro i j hij
      exact P.equivFin.symm.injective (Subtype.ext hij)
    · intro i
      exact hsub (P.equivFin.symm i).2
    · intro i j hij
      apply hpw (P.equivFin.symm i).2 (P.equivFin.symm j).2
      intro h
      exact hij (P.equivFin.symm.injective (Subtype.ext h))
  · rintro ⟨c, P, hinj, hmem, hsep⟩
    refine ⟨c, Finset.univ.image P, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj]
      simp
    · intro x hx
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hmem i
    · intro x hx y hy hxy
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      exact hsep i j (fun h => hxy (by rw [h]))

theorem one_realizable (X : ℝ) (hX : 0 ≤ X) : Realizable X (1 / 10) 1 := by
  refine ⟨0, fun _ => 0, ?_, ?_, ?_⟩
  · intro i j _
    exact Subsingleton.elim i j
  · intro i
    simp [hX]
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

theorem solution : type_of% @Erdos466.erdos_466.variants.graham := by
  intro X hX
  rw [siteN_eq]
  have hX0 : 0 < X := by linarith
  by_cases hsmall : Real.log X < 10
  · have h1 : 1 ≤ NP X (1 / 10) := realizable_le_N (by norm_num) (one_realizable X hX0.le)
    have h1r : (1 : ℝ) ≤ (NP X (1 / 10) : ℝ) := by exact_mod_cast h1
    linarith
  · push_neg at hsmall
    set L := Real.log X with hL
    set n : ℕ := ⌊L / 10⌋₊ + 1 with hn
    have hfl : (⌊L / 10⌋₊ : ℝ) ≤ L / 10 := Nat.floor_le (by linarith)
    have hlt : L / 10 < (n : ℝ) := by
      rw [hn]; push_cast; exact Nat.lt_floor_add_one _
    have hnle : (n : ℝ) ≤ L / 10 + 1 := by rw [hn]; push_cast; linarith
    have hl2 := Real.log_two_lt_d9
    have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : Real.log (2 * (4 : ℝ) ^ n) ≤ L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [h4]
      have hn0 : (0 : ℝ) ≤ n := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hnle (by linarith : (0 : ℝ) ≤ 2 * Real.log 2)]
    have hle : 2 * (4 : ℝ) ^ n ≤ X := by
      rw [← Real.log_le_log_iff (by positivity) hX0]
      exact hlog
    have := gLowerBound_of_radius n hle
    have hr : (n : ℝ) ≤ (NP X (1 / 10) : ℝ) := by exact_mod_cast this
    linarith

end Submission
