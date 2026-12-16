/-
Adapted from plby/lean-proofs, Erdos1119.lean
https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos1119.lean
Original work: formalised by Codex and GPT-5.6 Sol; (c) 2026 Boris Alexeev; theorem by Erdős.
Licensed under the Apache License, Version 2.0; see the LICENSE file in this repository.
Modified by PASLabs (2026): adapted to the Solve Open Problems statement and namespace.
-/
import FormalConjectures.ErdosProblems.«1119»

namespace Submission

open Cardinal Order

/- Adapted from B. Alexeev / Codex, plby/lean-proofs ErdosProblems/Erdos1119.lean. -/

/-- Two distinct entire functions coincide at only countably many points. -/
theorem coincidenceSet_countable {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hfg : f ≠ g) :
    {z : ℂ | f z = g z}.Countable := by
  have hdiff : Differentiable ℂ (fun z => f z - g z) := hf.sub hg
  obtain ⟨x, hx⟩ : ∃ x, f x - g x ≠ 0 := by
    by_contra h
    apply hfg
    funext z
    by_contra hz
    exact h ⟨z, sub_ne_zero.mpr hz⟩
  have han : AnalyticOnNhd ℂ (fun z => f z - g z) Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.2 hdiff
  have hcod :
      Set.preimage (fun z => f z - g z) ({0} : Set ℂ)ᶜ ∈ Filter.codiscrete ℂ :=
    han.preimage_zero_mem_codiscrete hx
  have hcod2 :
      (Set.preimage (fun z => f z - g z) ({0} : Set ℂ))ᶜ ∈ Filter.codiscrete ℂ := by
    simpa only [Set.preimage_compl] using hcod
  have hdisc : IsDiscrete (Set.preimage (fun z => f z - g z) ({0} : Set ℂ)) :=
    (compl_mem_codiscrete_iff.mp hcod2).2
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  change IsDiscrete {z : ℂ | f z - g z = 0} at hdisc
  simpa only [sub_eq_zero] using hdisc

/-- The cardinal argument common to the uncountable and countable positive cases. -/
theorem cardinality_le_of_succ_lt_continuum (m : Cardinal.{0}) (hm : ℵ₀ ≤ m)
    (hsucc : succ m < 𝔠) (F : Set (ℂ → ℂ))
    (hF : ∀ f ∈ F, Differentiable ℂ f)
    (hval : ∀ z : ℂ, Cardinal.mk {y : ℂ | ∃ f ∈ F, f z = y} ≤ m) :
    (Cardinal.mk F) ≤ m := by
  by_contra hle
  have hmF : m < (Cardinal.mk F) := lt_of_not_ge hle
  have hsuccF : succ m ≤ (Cardinal.mk F) := Order.succ_le_iff.2 hmF
  obtain ⟨G, hG⟩ := Cardinal.le_mk_iff_exists_set.1 hsuccF
  let funOf : G → ℂ → ℂ := fun g => g.1.1
  let I : Set (G × G) := {p | p.1 ≠ p.2}
  let collision : I → Set ℂ := fun p => {z | funOf p.1.1 z = funOf p.1.2 z}
  let bad : Set ℂ := ⋃ p : I, collision p
  have hinf : ℵ₀ ≤ succ m := hm.trans (lt_succ m).le
  have hI : (Cardinal.mk I) ≤ succ m := by
    calc
      (Cardinal.mk I) ≤ Cardinal.mk (G × G) := Cardinal.mk_set_le I
      _ = (Cardinal.mk G) * (Cardinal.mk G) := by simp only [Cardinal.mk_prod, Cardinal.lift_id]
      _ = succ m * succ m := by rw [hG]
      _ = succ m := Cardinal.mul_eq_self hinf
  have hcollision : ∀ p : I, Cardinal.mk (collision p) ≤ succ m := by
    intro p
    have hne : funOf p.1.1 ≠ funOf p.1.2 := by
      intro heq
      apply p.2
      apply Subtype.ext
      apply Subtype.ext
      exact heq
    have hc : (collision p).Countable := by
      apply coincidenceSet_countable
      · exact hF _ p.1.1.1.2
      · exact hF _ p.1.2.1.2
      · exact hne
    exact hc.le_aleph0.trans hinf
  have hsup : (⨆ p : I, Cardinal.mk (collision p)) ≤ succ m := by
    rcases isEmpty_or_nonempty I with hI0 | hI0
    · rw [ciSup_of_empty]
      exact bot_le
    · exact ciSup_le hcollision
  have hbad : (Cardinal.mk bad) ≤ succ m := by
    calc
      (Cardinal.mk bad) ≤ (Cardinal.mk I) * ⨆ p : I, Cardinal.mk (collision p) := Cardinal.mk_iUnion_le collision
      _ ≤ succ m := Cardinal.mul_le_of_le hinf hI hsup
  have hbad_lt : (Cardinal.mk bad) < (Cardinal.mk ℂ) := by
    rw [Cardinal.mk_complex]
    exact hbad.trans_lt hsucc
  obtain ⟨z, hz⟩ := Cardinal.compl_nonempty_of_mk_lt_mk hbad_lt
  let V : Set ℂ := {y | ∃ f ∈ F, f z = y}
  let ev : G → V := fun g => ⟨funOf g z, g.1.1, g.1.2, rfl⟩
  have hev : Function.Injective ev := by
    intro a b hab
    by_contra hne
    let p : I := ⟨(a, b), hne⟩
    have habv : funOf a z = funOf b z := congrArg Subtype.val hab
    have hzcollision : z ∈ collision p := by
      exact habv
    have hzbad : z ∈ bad := Set.mem_iUnion.2 ⟨p, hzcollision⟩
    exact hz hzbad
  have hGV : (Cardinal.mk G) ≤ (Cardinal.mk V) := Cardinal.mk_le_of_injective hev
  have hcontra : succ m ≤ m := by
    calc
      succ m = (Cardinal.mk G) := hG.symm
      _ ≤ (Cardinal.mk V) := hGV
      _ ≤ m := by simpa only [V] using hval z
  exact (lt_succ m).2 hcontra

theorem solution : type_of% @Erdos1119.erdos_1119.variants.erdos_wetzel := by
  intro h F hF hval
  have h0 : (ℵ_ 1 : Cardinal.{0}) < 𝔠 := by
    rw [← Cardinal.lift_lt]
    simpa [Cardinal.lift_aleph, Cardinal.lift_continuum] using h
  have hsucc : succ (ℵ₀ : Cardinal.{0}) < 𝔠 := by
    simpa only [Cardinal.succ_aleph0] using h0
  have hval2 : ∀ z : ℂ, Cardinal.mk {y : ℂ | ∃ f ∈ F, f z = y} ≤ (ℵ₀ : Cardinal.{0}) := fun z =>
    (hval z).le_aleph0
  exact Cardinal.le_aleph0_iff_set_countable.1
    (cardinality_le_of_succ_lt_continuum (ℵ₀ : Cardinal.{0}) le_rfl hsucc F hF hval2)

end Submission
