import FormalConjectures.ErdosProblems.«902»
namespace Submission
open Erdos902
theorem indeg {m : ℕ} {G : Digraph (Fin m)} (hm : 2 ≤ m) (hG : G.IsTournament)
    (hS : HasPropertyS G 2) [DecidableRel G.Adj] (v : Fin m) :
    3 ≤ (Finset.univ.filter (fun x => G.Adj x v)).card := by
  have dom : ∀ a b : Fin m, a ≠ b → ∃ x, G.Adj x a ∧ G.Adj x b := by
    intro a b hab
    obtain ⟨x, -, hx⟩ := hS {a, b} (Finset.card_pair hab)
    exact ⟨x, hx a (by simp), hx b (by simp)⟩
  have irr : ∀ a b, G.Adj a b → a ≠ b := by
    rintro a b h rfl; exact hG.1 a h
  have asy : ∀ a b, G.Adj a b → ¬ G.Adj b a := fun a b h => (hG.2 a b (irr a b h)).1 h
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨x, hxv, -⟩ := dom v w hw.symm
  obtain ⟨y, hyv, hyx⟩ := dom v x (irr x v hxv).symm
  obtain ⟨z, hzv, hzy⟩ := dom v y (irr y v hyv).symm
  have hzx : z ≠ x := by rintro rfl; exact asy _ _ hyx hzy
  have hc : ({x, y, z} : Finset (Fin m)).card = 3 :=
    Finset.card_eq_three.2 ⟨x, y, z, (irr _ _ hyx).symm, hzx.symm, (irr _ _ hzy).symm, rfl⟩
  rw [← hc]
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases ha with rfl | rfl | rfl <;> assumption
theorem solution : type_of% @Erdos902.erdos_902.variants.f_two := by
  classical
  have mem : 7 ∈ {m : ℕ | 2 ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G 2} := by
    refine ⟨by norm_num, ⟨fun a b => b - a ∈ ({1, 2, 4} : Finset (Fin 7))⟩,
      ⟨by decide, by decide⟩, ?_⟩
    intro E hE
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hE
    have key : ∀ a b : Fin 7, a ≠ b → ∃ x, x ≠ a ∧ x ≠ b ∧
        a - x ∈ ({1, 2, 4} : Finset (Fin 7)) ∧ b - x ∈ ({1, 2, 4} : Finset (Fin 7)) := by
      decide
    obtain ⟨x, hxa, hxb, ha, hb⟩ := key a b hab
    refine ⟨x, by simp [hxa, hxb], fun e he => ?_⟩
    rcases Finset.mem_insert.1 he with rfl | he
    · exact ha
    · rw [Finset.mem_singleton.1 he]
      exact hb
  refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨7, mem⟩ ?_)
  rintro m ⟨hm, G, hG, hS⟩
  have h1 : m * 3 ≤ ∑ v : Fin m, (Finset.univ.filter (fun x => G.Adj x v)).card := by
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
      (f := fun _ => 3) (fun v _ => indeg hm hG hS v)
    simpa using this
  have h2 : ∑ v : Fin m, (Finset.univ.filter (fun x => G.Adj x v)).card
      = ∑ v : Fin m, (Finset.univ.filter (fun x => G.Adj v x)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : ∀ v : Fin m, (Finset.univ.filter (fun x => G.Adj x v)).card
      + (Finset.univ.filter (fun x => G.Adj v x)).card = m - 1 := by
    intro v
    rw [← Finset.card_union_of_disjoint]
    · have : (Finset.univ.filter (fun x => G.Adj x v)) ∪ (Finset.univ.filter (fun x => G.Adj v x))
          = Finset.univ.erase v := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        constructor
        · rintro (h | h) rfl <;> exact hG.1 _ h
        · intro h
          by_cases hh : G.Adj x v
          · exact Or.inl hh
          · exact Or.inr ((hG.2 v x (Ne.symm h)).2 hh)
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    · rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact (hG.2 x v (by rintro rfl; exact hG.1 _ hx)).1 hx hy
  have h4 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m)) = _) (fun v _ => h3 v)
  rw [Finset.sum_add_distrib, ← h2] at h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h4
  by_contra hlt
  push Not at hlt
  interval_cases m <;> omega
end Submission
