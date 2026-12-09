import FATEH.«21»
namespace Submission

abbrev A := ZMod 3 × ZMod 9

def P (p : A × A) : Prop := 3 • p.1 = 0 ∧ ∀ x : A, x.1.val • p.1 + x.2.val • p.2 = 0 → x = 0

instance : DecidablePred P := fun p => by unfold P; infer_instance

theorem decomp : ∀ x : A, x = x.1.val • ((1, 0) : A) + x.2.val • ((0, 1) : A) := by
  decide +kernel

theorem nine : ∀ v : A, 9 • v = 0 := by decide +kernel

theorem three10 : 3 • ((1, 0) : A) = 0 := by decide +kernel

theorem cardP : (Finset.univ.filter P).card = 108 := by decide +kernel

theorem modsmul {u : A} {n : ℕ} (h : n • u = 0) (m : ℕ) : (m % n) • u = m • u := by
  conv_rhs => rw [← Nat.mod_add_div m n]
  rw [add_nsmul, mul_nsmul, h, nsmul_zero, add_zero]

theorem solution : type_of% @card_addAut_eq_108 := by
  let Φ : AddAut A → A × A := fun φ => (φ (1, 0), φ (0, 1))
  have hφ : ∀ φ : AddAut A, ∀ x : A, φ x = x.1.val • φ (1, 0) + x.2.val • φ (0, 1) := by
    intro φ x
    conv_lhs => rw [decomp x]
    rw [map_add, map_nsmul, map_nsmul]
  have hinj : Function.Injective Φ := by
    intro φ ψ h
    simp only [Φ, Prod.mk.injEq] at h
    ext1 x
    rw [hφ φ x, hφ ψ x, h.1, h.2]
  have hrange : Set.range Φ = {p | P p} := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨φ, hφe⟩
      simp only [Φ, Prod.mk.injEq] at hφe
      obtain ⟨rfl, rfl⟩ := hφe
      show P _
      refine ⟨?_, fun x hx => ?_⟩
      · show 3 • φ (1, 0) = 0
        rw [← map_nsmul, three10, map_zero]
      · change x.1.val • φ (1, 0) + x.2.val • φ (0, 1) = 0 at hx
        rw [← hφ φ x] at hx
        exact (map_eq_zero_iff φ φ.injective).1 hx
    · rintro ⟨h3, hz⟩
      change 3 • u = 0 at h3
      change ∀ x : A, x.1.val • u + x.2.val • v = 0 → x = 0 at hz
      let f : A →+ A :=
        { toFun := fun x => x.1.val • u + x.2.val • v
          map_zero' := by simp
          map_add' := by
            intro x y
            simp only [Prod.fst_add, Prod.snd_add, ZMod.val_add]
            rw [modsmul h3, modsmul (nine v), add_nsmul, add_nsmul]
            abel }
      have finj : Function.Injective f := (injective_iff_map_eq_zero f).2 hz
      have fbij : Function.Bijective f := ⟨finj, Finite.injective_iff_surjective.1 finj⟩
      refine ⟨AddEquiv.ofBijective f fbij, ?_⟩
      show ((1 : ZMod 3).val • u + (0 : ZMod 9).val • v, (0 : ZMod 3).val • u + (1 : ZMod 9).val • v) = (u, v)
      rw [show (1 : ZMod 3).val = 1 from rfl, show (0 : ZMod 9).val = 0 from rfl,
        show (0 : ZMod 3).val = 0 from rfl, show (1 : ZMod 9).val = 1 from rfl]
      simp
  calc Nat.card (AddAut A) = Nat.card (Set.range Φ) := Nat.card_congr (Equiv.ofInjective Φ hinj)
    _ = Nat.card {p // P p} := by rw [hrange]; try rfl
    _ = 108 := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype, cardP]

end Submission
