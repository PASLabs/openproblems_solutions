import FormalConjectures.WrittenOnTheWallII.GraphConjecture91
namespace Submission

open SimpleGraph

universe u

/-- Talwar's 11-vertex graph (graph6 `JBza_CB?wF_`): `K₃,₃` minus an edge on `0..5`,
a `K₅` on `6..10`, joined by the edges `1-6`, `3-6`. -/
def edges : List (ℕ × ℕ) :=
  [(1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (0, 5), (1, 5), (2, 5), (1, 6), (3, 6),
   (6, 7), (6, 8), (7, 8), (6, 9), (7, 9), (8, 9), (6, 10), (7, 10), (8, 10), (9, 10)]

abbrev V : Type u := ULift.{u} (Fin 11)

def GG : SimpleGraph V.{u} where
  Adj x y := (x.down.val, y.down.val) ∈ edges ∨ (y.down.val, x.down.val) ∈ edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x => by
    obtain ⟨i⟩ := x
    revert i
    decide⟩

instance GG_dec : DecidableRel GG.{u}.Adj := fun x y =>
  inferInstanceAs (Decidable ((x.down.val, y.down.val) ∈ edges ∨ (y.down.val, x.down.val) ∈ edges))

lemma reach (i j : Fin 11) (h : GG.{u}.Adj ⟨i⟩ ⟨j⟩ := by decide) : GG.{u}.Reachable ⟨i⟩ ⟨j⟩ :=
  h.reachable

lemma GG_connected : GG.{u}.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨6⟩, ?_⟩
  rintro ⟨i⟩
  fin_cases i
  · exact (reach 6 1).trans ((reach 1 4).trans (reach 4 0))
  · exact reach 6 1
  · exact (reach 6 1).trans ((reach 1 4).trans (reach 4 2))
  · exact reach 6 3
  · exact (reach 6 1).trans (reach 1 4)
  · exact (reach 6 1).trans (reach 1 5)
  · exact Reachable.refl _
  · exact reach 6 7
  · exact reach 6 8
  · exact reach 6 9
  · exact reach 6 10

lemma b_ge : 8 ≤ largestInducedBipartiteSubgraphSize GG.{u} := by
  unfold largestInducedBipartiteSubgraphSize
  apply le_csSup
  · refine ⟨Fintype.card V.{u}, ?_⟩
    rintro n ⟨t, _, rfl⟩
    exact t.card_le_univ
  refine ⟨{⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨7⟩, ⟨8⟩},
    (induce_isBipartite_iff_exists_coloring GG _).mpr ⟨fun v =>
      if v.down.val = 0 ∨ v.down.val = 1 ∨ v.down.val = 2 ∨ v.down.val = 7 then 0 else 1,
      by decide⟩, by decide⟩

lemma not_acyc {s : Finset V.{u}} {k : ℕ} (f : Fin (k + 3) → V.{u}) (hs : ∀ i, f i ∈ s)
    (hinj : Function.Injective f)
    (hadj : ∀ i j : Fin (k + 3), ((i - j).val = 1 ∨ (j - i).val = 1) → GG.Adj (f i) (f j)) :
    ¬ (GG.induce (s : Set V.{u})).IsAcyclic := by
  intro hac
  rw [isAcyclic_iff_free_cycleGraph] at hac
  refine hac (k + 3) (by omega) ⟨⟨⟨fun i => ⟨f i, hs i⟩, fun {i j} h => ?_⟩, fun i j h => ?_⟩⟩
  · rw [cycleGraph_adj'] at h
    exact hadj i j h
  · exact hinj (congrArg Subtype.val h)

lemma K5_adj : ∀ x y : V.{u}, 6 ≤ x.down.val → 6 ≤ y.down.val → x ≠ y → GG.Adj x y := by
  decide

lemma c4 {s : Finset V.{u}} (a b c d : Fin 11) (ha : (⟨a⟩ : V.{u}) ∈ s) (hb : (⟨b⟩ : V.{u}) ∈ s)
    (hc : (⟨c⟩ : V.{u}) ∈ s) (hd : (⟨d⟩ : V.{u}) ∈ s)
    (hinj : Function.Injective (![⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩] : Fin 4 → V.{u}))
    (hadj : ∀ i j : Fin 4, ((i - j).val = 1 ∨ (j - i).val = 1) →
      GG.Adj ((![⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩] : Fin 4 → V.{u}) i) ((![⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩] : Fin 4 → V.{u}) j)) :
    ¬ (GG.induce (s : Set V.{u})).IsAcyclic :=
  not_acyc (k := 1) _ (by intro i; fin_cases i <;> assumption) hinj hadj

lemma f_le : largestInducedForestSize GG.{u} ≤ 6 := by
  unfold largestInducedForestSize
  apply csSup_le'
  rintro n ⟨s, hs, rfl⟩
  by_contra hlt
  push_neg at hlt
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := s) (fun v : V.{u} => 6 ≤ v.down.val)
  by_cases hK : 3 ≤ (s.filter (fun v : V.{u} => 6 ≤ v.down.val)).card
  · obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (by omega : 2 <
      (s.filter (fun v : V.{u} => 6 ≤ v.down.val)).card)
    rw [Finset.mem_filter] at ha hb hc
    have hK6 : ∀ i : Fin 3, 6 ≤ ((![a, b, c] : Fin 3 → V.{u}) i).down.val := by
      intro i; fin_cases i
      · exact ha.2
      · exact hb.2
      · exact hc.2
    have hinj : Function.Injective (![a, b, c] : Fin 3 → V.{u}) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    apply not_acyc (k := 0) (![a, b, c]) ?_ hinj ?_ hs
    · intro i; fin_cases i
      · exact ha.1
      · exact hb.1
      · exact hc.1
    · intro i j h
      apply K5_adj _ _ (hK6 i) (hK6 j)
      intro heq
      have := hinj heq
      subst this
      simp at h
  · have hB : 5 ≤ (s.filter (fun v : V.{u} => ¬ 6 ≤ v.down.val)).card := by omega
    have key : ∀ x y : V.{u}, x ≠ y → x.down.val < 6 → y.down.val < 6 → x ∉ s → y ∉ s → False := by
      intro x y hxy hx hy hxs hys
      have hsub : s.filter (fun v : V.{u} => ¬ 6 ≤ v.down.val) ⊆
          ((Finset.univ.filter (fun v : V.{u} => ¬ 6 ≤ v.down.val)).erase x).erase y := by
        intro z hz
        rw [Finset.mem_filter] at hz
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
        · rintro rfl; exact hys hz.1
        · rintro rfl; exact hxs hz.1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩
      have h6 : (Finset.univ.filter (fun v : V.{u} => ¬ 6 ≤ v.down.val)).card = 6 := by decide
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩), h6] at hc
      omega
    have get : ∀ x y : Fin 11, x ≠ y → x.val < 6 → y.val < 6 → (⟨x⟩ : V.{u}) ∉ s →
        (⟨y⟩ : V.{u}) ∈ s := by
      intro x y hxy hx hy hxs
      by_contra hys
      exact key ⟨x⟩ ⟨y⟩ (fun h => hxy (congrArg ULift.down h)) hx hy hxs hys
    by_cases h1 : (⟨1⟩ : V.{u}) ∈ s
    · by_cases h2 : (⟨2⟩ : V.{u}) ∈ s
      · by_cases h4 : (⟨4⟩ : V.{u}) ∈ s
        · by_cases h5 : (⟨5⟩ : V.{u}) ∈ s
          · exact c4 1 4 2 5 h1 h4 h2 h5 (by decide) (by decide) hs
          · exact c4 1 3 2 4 h1 (get 5 3 (by decide) (by decide) (by decide) h5) h2 h4
              (by decide) (by decide) hs
        · exact c4 1 3 2 5 h1 (get 4 3 (by decide) (by decide) (by decide) h4) h2
            (get 4 5 (by decide) (by decide) (by decide) h4) (by decide) (by decide) hs
      · exact c4 0 4 1 5 (get 2 0 (by decide) (by decide) (by decide) h2)
          (get 2 4 (by decide) (by decide) (by decide) h2) h1
          (get 2 5 (by decide) (by decide) (by decide) h2) (by decide) (by decide) hs
    · exact c4 0 4 2 5 (get 1 0 (by decide) (by decide) (by decide) h1)
        (get 1 4 (by decide) (by decide) (by decide) h1)
        (get 1 2 (by decide) (by decide) (by decide) h1)
        (get 1 5 (by decide) (by decide) (by decide) h1) (by decide) (by decide) hs

/-- A clique cover of each neighbourhood, used to bound its independence number. -/
def cov (v x : Fin 11) : ℕ :=
  match v.val with
  | 0 => x.val - 4
  | 1 => if x.val = 3 ∨ x.val = 6 then 0 else x.val - 3
  | 2 => x.val - 3
  | 3 => if x.val = 2 then 1 else 0
  | 4 => x.val
  | 5 => x.val
  | 6 => if x.val ≤ 3 then 0 else 1
  | _ => 0

def bnd (v : Fin 11) : ℕ := [2, 3, 3, 2, 3, 3, 2, 1, 1, 1, 1].getD v.val 0

lemma cov_lt : ∀ v x : V.{u}, GG.Adj v x → cov v.down x.down < bnd v.down := by
  decide

lemma cov_adj : ∀ v x y : V.{u}, GG.Adj v x → GG.Adj v y → cov v.down x.down = cov v.down y.down →
    x ≠ y → GG.Adj x y := by
  decide

lemma indep_le (v : V.{u}) : indepNeighborsCard GG v ≤ bnd v.down := by
  unfold indepNeighborsCard
  obtain ⟨t, ht⟩ := (GG.induce (GG.neighborSet v)).exists_isNIndepSet_indepNum
  rw [← ht.card_eq]
  have h := Finset.card_le_card_of_injOn (fun x : GG.neighborSet v => cov v.down x.1.down)
    (t := Finset.range (bnd v.down))
    (fun x _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (cov_lt v x.1 x.2))) (by
      intro x hx y hy hxy
      by_contra hne
      have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
      exact ht.isIndepSet hx hy hne (cov_adj v x.1 y.1 x.2 y.2 hxy hne'))
  simpa using h

lemma l_le : l GG.{u} ≤ 2 := by
  unfold l averageIndepNeighbors indepNeighbors
  have hsum : ∑ v : V.{u}, indepNeighborsCard GG v ≤ 22 := by
    calc ∑ v : V.{u}, indepNeighborsCard GG v ≤ ∑ v : V.{u}, bnd v.down :=
          Finset.sum_le_sum (fun v _ => indep_le v)
      _ = 22 := by decide
  have hsum' : (∑ v : V.{u}, (indepNeighborsCard GG v : ℝ)) ≤ 22 := by exact_mod_cast hsum
  have hcard : (Fintype.card V.{u} : ℝ) = 11 := by simp
  rw [hcard, div_le_iff₀ (by norm_num)]
  linarith

lemma l_nonneg : 0 ≤ l GG.{u} := by
  unfold l averageIndepNeighbors indepNeighbors
  apply div_nonneg
  · exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  · exact Nat.cast_nonneg _

theorem main : ¬ ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α],
      ∀ (G : SimpleGraph α) (_ : G.Connected),
        b G ≤ 1 + (G.largestInducedForestSize : ℝ) * ⌈l G⌉ / 2 := by
  intro h
  have h1 := h (α := V.{u}) GG GG_connected
  have hb : (8 : ℝ) ≤ b GG.{u} := by
    unfold b
    exact_mod_cast b_ge
  have hf : (GG.{u}.largestInducedForestSize : ℝ) ≤ 6 := by exact_mod_cast f_le
  have hc : ⌈l GG.{u}⌉ ≤ 2 := Int.ceil_le.mpr (by exact_mod_cast l_le)
  have hc0 : 0 ≤ ⌈l GG.{u}⌉ := Int.ceil_nonneg l_nonneg
  have hc' : ((⌈l GG.{u}⌉ : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hc
  have hc0' : (0 : ℝ) ≤ ((⌈l GG.{u}⌉ : ℤ) : ℝ) := by exact_mod_cast hc0
  have hprod : (GG.{u}.largestInducedForestSize : ℝ) * ⌈l GG.{u}⌉ ≤ 6 * 2 :=
    mul_le_mul hf hc' hc0' (by norm_num)
  linarith

theorem solution : type_of% @WrittenOnTheWallII.GraphConjecture91.conjecture91 := main

end Submission
