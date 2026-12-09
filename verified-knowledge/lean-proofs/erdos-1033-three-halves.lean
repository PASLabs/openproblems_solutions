import FormalConjectures.ErdosProblems.«1033»

namespace Submission

open SimpleGraph

/-- `K_{10,15}` plus a matching of 7 edges inside the part of size 15. -/
def adjB (i j : Fin 25) : Bool :=
  i != j && (((i.val < 10) != (j.val < 10)) || (10 ≤ i.val && 10 ≤ j.val && i.val / 2 == j.val / 2))

def G0 : SimpleGraph (Fin 25) where
  Adj i j := adjB i j = true
  symm := by
    have h : ∀ i j : Fin 25, adjB i j = true → adjB j i = true := by decide
    exact ⟨fun i j hij => h i j hij⟩
  loopless := by
    have h : ∀ i : Fin 25, ¬ adjB i i = true := by decide
    exact ⟨fun i hi => h i hi⟩

instance instDecG0 : DecidableRel G0.Adj := fun i j => inferInstanceAs (Decidable (adjB i j = true))

def fdeg (v : Fin 25) : ℕ := if v.val < 10 then 15 else if v.val = 24 then 10 else 11

lemma deg_eq (v : Fin 25) : G0.degree v = fdeg v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  revert v
  decide +kernel

lemma tri_bound : ∀ a b c : Fin 25, G0.Adj a b → G0.Adj a c → G0.Adj b c →
    fdeg a + fdeg b + fdeg c ≤ 37 := by
  decide +kernel

theorem solution : type_of% @Erdos1033.erdos_1033.variants.three_halves := by
  intro h
  have hsum : ∑ v, G0.degree v = 314 := by
    simp only [deg_eq]
    decide +kernel
  have hE : G0.edgeFinset.card = 157 := by
    have := G0.sum_degrees_eq_twice_card_edges
    omega
  obtain ⟨t, ht, hs⟩ := h 25 G0 (by rw [hE]; norm_num)
  rw [is3Clique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ht
  have hb := tri_bound a b c hab hac hbc
  rw [Finset.sum_insert (by simp [hab.ne, hac.ne]), Finset.sum_insert (by simp [hbc.ne]),
    Finset.sum_singleton, deg_eq, deg_eq, deg_eq] at hs
  omega

end Submission
