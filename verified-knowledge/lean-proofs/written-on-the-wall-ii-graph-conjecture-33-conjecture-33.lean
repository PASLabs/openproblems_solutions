import FormalConjectures.WrittenOnTheWallII.GraphConjecture33
namespace Submission

open SimpleGraph

/-! Counterexample on 26 vertices: vertex `0` (the unique maximum-degree vertex, degree 7)
has 6 pendant leaves `20..25` and a path `0-1-2-3-4-5`; `5..8` form a `K₄`;
`6, 7, 8` carry three leaves each (`9..17`) and `5` carries two leaves (`18, 19`).
Longest induced path has 9 vertices, while the average distance from `0` is `114/25`. -/

/-- Parent of each non-clique vertex (junk `99` for the root and for `6, 7, 8`). -/
def par (i : ℕ) : ℕ :=
  [99, 0, 1, 2, 3, 4, 99, 99, 99, 6, 6, 6, 7, 7, 7, 8, 8, 8, 5, 5, 0, 0, 0, 0, 0, 0].getD i 99

abbrev inQ (i : ℕ) : Prop := 5 ≤ i ∧ i ≤ 8

def GG : SimpleGraph (Fin 26) where
  Adj i j := (inQ i.val ∧ inQ j.val ∧ i ≠ j) ∨ par i.val = j.val ∨ par j.val = i.val
  symm := ⟨fun i j h => by
    rcases h with ⟨a, b, c⟩ | h | h
    · exact Or.inl ⟨b, a, Ne.symm c⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun i h => by
    revert h
    revert i
    unfold inQ par
    decide⟩

instance GG_dec : DecidableRel GG.Adj := fun i j =>
  inferInstanceAs (Decidable ((inQ i.val ∧ inQ j.val ∧ i ≠ j) ∨ par i.val = j.val ∨ par j.val = i.val))

/-- Distance from `0`. -/
def hd (i : ℕ) : ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 1, 1, 1, 1, 1, 1].getD i 0

lemma hd_lip : ∀ a b : Fin 26, GG.Adj a b → hd b.val ≤ hd a.val + 1 := by
  unfold GG hd par inQ
  decide

lemma par_adj : ∀ v : Fin 26, v ≠ 0 →
    ∃ w : Fin 26, GG.Adj w v ∧ hd w.val + 1 = hd v.val := by
  unfold GG hd par inQ
  decide

lemma reach0 : ∀ v : Fin 26, GG.Reachable 0 v := by
  intro v
  induction h : hd v.val generalizing v with
  | zero =>
    have : v = 0 := by revert h; revert v; unfold hd; decide
    subst this; rfl
  | succ k ih =>
    have hv : v ≠ 0 := by rintro rfl; simp [hd] at h
    obtain ⟨w, hw, hwd⟩ := par_adj v hv
    exact (ih w (by omega)).trans hw.reachable

lemma GG_connected : GG.Connected :=
  (connected_iff_exists_forall_reachable _).mpr ⟨0, reach0⟩

lemma walk_bound {a b : Fin 26} (p : GG.Walk a b) : hd b.val ≤ hd a.val + p.length := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    have := hd_lip _ _ hadj
    simp only [Walk.length_cons]
    omega

lemma dist_ge (v : Fin 26) : hd v.val ≤ GG.dist 0 v := by
  obtain ⟨p, hp⟩ := (reach0 v).exists_walk_length_eq_dist
  have := walk_bound p
  have h0 : hd (0 : Fin 26).val = 0 := rfl
  omega

lemma deg_lt : ∀ v : Fin 26, v ≠ 0 → GG.degree v < GG.degree 0 := by
  decide +kernel

lemma maxdeg : GG.maxDegree = GG.degree 0 :=
  le_antisymm (GG.maxDegree_le_of_forall_degree_le _ (fun v => by
    by_cases hv : v = 0
    · subst hv; exact le_rfl
    · exact (deg_lt v hv).le)) (GG.degree_le_maxDegree 0)

lemma leaf : ∀ v a b : Fin 26, 9 ≤ v.val → GG.Adj v a → GG.Adj v b → a = b := by
  unfold GG par inQ
  decide

lemma path_le : path GG ≤ 9 := by
  apply path_le_of_not_exists_inducedPath_succ
  rintro ⟨e, hinj, hadj⟩
  -- interior vertices `e 1, …, e 8`
  let f : Fin 8 → Fin 26 := fun k => e ⟨k.val + 1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro k l h
    have := hinj h
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)
  have hcore : ∀ k : Fin 8, (f k).val ≤ 8 := by
    intro k
    by_contra hlt
    have hlt' : 9 ≤ (e ⟨k.val + 1, by omega⟩).val := by
      simp only [f, not_le] at hlt; omega
    have h1 := (hadj ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩).mpr (Or.inr rfl)
    have h2 := (hadj ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩).mpr (Or.inl rfl)
    have := hinj (leaf _ _ _ hlt' h1 h2)
    simp only [Fin.mk.injEq] at this
    omega
  have hQ : (Finset.univ.filter (fun k : Fin 8 => 5 ≤ (f k).val)).card ≤ 2 := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    have adjQ : ∀ k l : Fin 8, 5 ≤ (f k).val → 5 ≤ (f l).val → k ≠ l →
        k.val + 1 + 1 = l.val + 1 ∨ l.val + 1 + 1 = k.val + 1 := by
      intro k l hk hl hkl
      have hne : f k ≠ f l := fun h => hkl (hf_inj h)
      have hA : GG.Adj (f k) (f l) := Or.inl ⟨⟨hk, hcore k⟩, ⟨hl, hcore l⟩, hne⟩
      exact (hadj _ _).mp hA
    have h1 := adjQ a b ha hb hab
    have h2 := adjQ a c ha hc hac
    have h3 := adjQ b c hb hc hbc
    have : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    omega
  have hS : (Finset.univ.filter (fun k : Fin 8 => ¬ 5 ≤ (f k).val)).card ≤ 5 := by
    have := Finset.card_le_card_of_injOn f
      (s := Finset.univ.filter (fun k : Fin 8 => ¬ 5 ≤ (f k).val))
      (t := Finset.univ.filter (fun v : Fin 26 => v.val < 5))
      (fun k hk => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
        omega⟩))
      (fun k _ l _ h => hf_inj h)
    have h5 : (Finset.univ.filter (fun v : Fin 26 => v.val < 5)).card = 5 := by decide +kernel
    omega
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 8))) (fun k : Fin 8 => 5 ≤ (f k).val)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  omega

theorem solution : type_of% @WrittenOnTheWallII.GraphConjecture33.conjecture33 := by
  intro h
  have h1 := h (Fin 26) GG GG_connected
  simp only at h1
  classical
  have hM : ∀ v : Fin 26, GG.degree v = GG.maxDegree ↔ v = 0 := by
    intro v
    rw [maxdeg]
    constructor
    · intro hv
      by_contra hne
      exact absurd hv (deg_lt v hne).ne
    · rintro rfl; rfl
  have hdist0 : ∀ v : Fin 26, GG.dist 0 v = 0 ↔ v = 0 := by
    intro v
    constructor
    · intro hv
      by_contra hne
      have := dist_ge v
      have key : ∀ w : Fin 26, w ≠ 0 → hd w.val ≥ 1 := by unfold hd; decide
      have := key v hne
      omega
    · rintro rfl; exact dist_self
  set pairs := (({v | GG.degree v = GG.maxDegree} : Set (Fin 26)).toFinset ×ˢ Finset.univ).filter
    (fun p : Fin 26 × Fin 26 => GG.dist p.1 p.2 ≠ 0) with hpairs
  have hP : pairs = ({0} : Finset (Fin 26)) ×ˢ (Finset.univ.erase 0) := by
    ext ⟨a, b⟩
    simp only [hpairs, Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_setOf_eq,
      Finset.mem_univ, and_true, Finset.mem_singleton, Finset.mem_erase, ne_eq, hM]
    constructor
    · rintro ⟨rfl, hb⟩
      exact ⟨rfl, fun hb0 => hb ((hdist0 b).mpr hb0)⟩
    · rintro ⟨rfl, hb⟩
      exact ⟨rfl, fun hb0 => hb ((hdist0 b).mp hb0)⟩
  have hcard : (pairs.card : ℝ) = 25 := by
    rw [hP]; simp
  have hsum : (114 : ℝ) ≤ ∑ p ∈ pairs, (GG.dist p.1 p.2 : ℝ) := by
    rw [hP, Finset.sum_product, Finset.sum_singleton]
    have hnat : 114 ≤ ∑ v ∈ Finset.univ.erase (0 : Fin 26), GG.dist 0 v := by
      calc 114 = ∑ v ∈ Finset.univ.erase (0 : Fin 26), hd v.val := by decide +kernel
        _ ≤ ∑ v ∈ Finset.univ.erase (0 : Fin 26), GG.dist 0 v :=
          Finset.sum_le_sum (fun v _ => dist_ge v)
    exact_mod_cast hnat
  have hpath : (path GG : ℤ) ≤ 9 := by exact_mod_cast path_le
  have hceil : (9 : ℤ) < ⌈2 * ((∑ p ∈ pairs, (GG.dist p.1 p.2 : ℝ)) / pairs.card)⌉ := by
    rw [Int.lt_ceil, hcard]
    push_cast
    linarith
  have := h1
  omega

end Submission
