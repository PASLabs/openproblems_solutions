import FormalConjectures.ErdosProblems.«1171»
namespace Submission
open Cardinal Ordinal
theorem solution : type_of% @Erdos1171.erdos_1171.variants.mono_k := by
  intro j k hjk hk col
  obtain ⟨e⟩ : Nonempty (((· < ·) : (ω_ 1 ^ 2 : Ordinal.{u_1}).ToType → _ → Prop) ≃r
      ((· < ·) : (ω_ 1 ^ 2 : Ordinal.{u_2}).ToType → _ → Prop)) := by
    rw [← Ordinal.lift_type_eq.{u_1, u_2, 0}, Ordinal.type_toType, Ordinal.type_toType]
    simp [sq, Ordinal.lift_omega]
  -- transport a set along `e`, keeping its order type and cardinality
  have hiso : ∀ A : Set (ω_ 1 ^ 2 : Ordinal.{u_1}).ToType,
      Nonempty (((· < ·) : A → A → Prop) ≃r ((· < ·) : (Set.image e A) → (Set.image e A) → Prop)) :=
    fun A => ⟨⟨e.toEquiv.image A, by
      intro a b
      change e a.1 < e b.1 ↔ a.1 < b.1
      exact e.map_rel_iff⟩⟩
  rcases hk (fun z => Fin.castLE (by omega) (col (Sym2.map e z))) with
    ⟨A, hA, hT⟩ | ⟨i, A, hA, hc⟩
  · left
    refine ⟨Set.image e A, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      have hxy2 : x ≠ y := fun h => hxy (h ▸ rfl)
      have := congrArg Fin.val (hA x hx y hy hxy2)
      simp only [Sym2.map_mk, Fin.val_castLE] at this
      exact Fin.ext (by simpa using this)
    · obtain ⟨f⟩ := hiso A
      have h1 := Ordinal.lift_type_eq.{u_1, u_2, 0}.mpr ⟨f⟩
      rw [hT] at h1
      have h2 : lift.{u_2} (ω_ 1 * ω : Ordinal.{u_1}) = lift.{u_1} (ω_ 1 * ω : Ordinal.{u_2}) := by
        simp [Ordinal.lift_omega]
      rw [h2] at h1
      exact (Ordinal.lift_inj.mp h1).symm
  · right
    have h2 : (2 : Cardinal) ≤ Cardinal.mk A := by rw [hc]; norm_num
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hne⟩ := Cardinal.two_le_iff.mp h2
    have hxy : x ≠ y := fun h => hne (Subtype.ext h)
    have hv := congrArg Fin.val (hA x hx y hy hxy)
    simp only [Sym2.map_mk, Fin.val_castLE, Fin.val_succ] at hv
    have hi : (i : ℕ) < j := by have := (col s(e x, e y)).isLt; omega
    refine ⟨⟨i, hi⟩, Set.image e A, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      have hab2 : a ≠ b := fun h => hab (h ▸ rfl)
      have := congrArg Fin.val (hA a ha b hb hab2)
      simp only [Sym2.map_mk, Fin.val_castLE, Fin.val_succ] at this
      exact Fin.ext (by simpa using this)
    · have h3 := Cardinal.lift_mk_eq.{u_1, u_2, 0}.mpr ⟨e.toEquiv.image A⟩
      rw [hc] at h3
      simpa using h3.symm
end Submission
