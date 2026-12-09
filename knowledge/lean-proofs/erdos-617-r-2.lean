import FormalConjectures.ErdosProblems.«617»
namespace Submission
noncomputable def dir (p : ℕ) [Fact p.Prime] (u v : ZMod p × ZMod p) : ZMod p :=
  if u.1 = v.1 then 0 else (v.2 - u.2) / (v.1 - u.1)
lemma dir_symm (p : ℕ) [Fact p.Prime] (u v : ZMod p × ZMod p) : dir p u v = dir p v u := by
  unfold dir
  by_cases h : u.1 = v.1
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h), ← neg_div_neg_eq, neg_sub, neg_sub]
theorem solution : type_of% @Erdos617.erdos_617.variants.r2 := by
  apply Nat.infinite_setOf_prime.mono
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨ZMod p × ZMod p, inferInstance, inferInstance, by simp [ZMod.card, sq], ?_⟩
  refine ⟨Sym2.lift ⟨fun u v => ⟨(dir p u v).val, ZMod.val_lt _⟩, fun u v =>
    Fin.ext (congrArg ZMod.val (dir_symm p u v))⟩, ?_⟩
  intro S hS k
  obtain ⟨u, hu, v, hv, huv, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := (Finset.univ : Finset (ZMod p))) (s := S) (f := fun w : ZMod p × ZMod p => w.2 - (k.val : ZMod p) * w.1)
    (by simp [ZMod.card, hS]) (by intro _ _; simp)
  refine ⟨u, hu, v, hv, huv, ?_⟩
  have h1 : u.1 ≠ v.1 := by
    intro h; apply huv
    refine Prod.ext h ?_
    rw [h] at he; linear_combination he
  have h2 : (v.2 - u.2) / (v.1 - u.1) = (k.val : ZMod p) := by
    rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm h1))]; linear_combination -he
  rw [Sym2.lift_mk]
  apply Fin.ext
  show (dir p u v).val = k.val
  unfold dir
  rw [if_neg h1, h2, ZMod.val_natCast_of_lt k.isLt]
end Submission
