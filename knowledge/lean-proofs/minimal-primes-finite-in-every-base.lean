import FormalConjectures.Wikipedia.MinimalPrime
namespace Submission

theorem solution : type_of% @MinimalPrime.minimal_primes_finite_in_every_base := by
  intro b
  set S := {p : ℕ | MinimalPrime.IsMinimalPrimeInBase b p} with hS
  let R : ℕ → ℕ → Prop := fun p q => (Nat.digits b p).Sublist (Nat.digits b q)
  have hfin : {d : ℕ | d < b}.Finite := Set.finite_lt_nat b
  have hpwo0 : {d : ℕ | d < b}.PartiallyWellOrderedOn (fun x y : ℕ => x = y) :=
    hfin.partiallyWellOrderedOn
  have hhig := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
    (fun x y : ℕ => x = y) hpwo0
  have hpwo : S.PartiallyWellOrderedOn R := by
    rw [Set.partiallyWellOrderedOn_iff_exists_lt] at hhig ⊢
    intro f hf
    have hb : ∀ n, 2 ≤ b := fun n => (hf n).1
    obtain ⟨m, n, hmn, h⟩ := hhig (fun n => Nat.digits b (f n)) (fun n x hx =>
      Nat.digits_lt_base (hb n) hx)
    refine ⟨m, n, hmn, ?_⟩
    rw [List.sublistForall₂_iff] at h
    obtain ⟨l, hl, hsub⟩ := h
    rw [List.forall₂_eq_eq_eq] at hl
    subst hl
    exact hsub
  have hanti : IsAntichain R S := by
    intro p hp q hq hne hR
    exact hq.2.2 ⟨p, hp.2.1, hne, hR⟩
  exact hanti.finite_of_partiallyWellOrderedOn hpwo

end Submission
