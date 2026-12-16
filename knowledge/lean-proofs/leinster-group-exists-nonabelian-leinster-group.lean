import FormalConjectures.Wikipedia.LeinsterGroup
namespace Submission
open QuaternionGroup
abbrev Q := QuaternionGroup 3
def fs : Fin 5 → Finset Q := ![{a 0}, {a 0, a 3}, {a 0, a 2, a 4},
  {a 0, a 1, a 2, a 3, a 4, a 5}, Finset.univ]
def S (k : Fin 5) : Subgroup Q where
  carrier := {g | g ∈ fs k}
  mul_mem' := by
    intro x y hx hy
    exact (by decide +kernel : ∀ k, ∀ x y : Q, x ∈ fs k → y ∈ fs k → x * y ∈ fs k) k x y hx hy
  one_mem' := (by decide +kernel : ∀ k, (1 : Q) ∈ fs k) k
  inv_mem' := by
    intro x hx
    exact (by decide +kernel : ∀ k, ∀ x : Q, x ∈ fs k → x⁻¹ ∈ fs k) k x hx
theorem mem_S (k : Fin 5) (g : Q) : g ∈ S k ↔ g ∈ fs k := Iff.rfl
theorem normal_S (k : Fin 5) : (S k).Normal :=
  ⟨fun x hx g => (by decide +kernel : ∀ k, ∀ x : Q, x ∈ fs k → ∀ g, g * x * g⁻¹ ∈ fs k) k x hx g⟩
theorem card_S (k : Fin 5) : Nat.card (S k) = (fs k).card :=
  Nat.subtype_card (fs k) (fun _ => Iff.rfl)
def T (k : Fin 5) : {H : Subgroup Q // H.Normal} := ⟨S k, normal_S k⟩
theorem T_inj : Function.Injective T := by
  intro i j h
  have h1 : S i = S j := congrArg Subtype.val h
  have h2 : (fs i).card = (fs j).card := by rw [← card_S, ← card_S, h1]
  exact (by decide +kernel : ∀ i j, (fs i).card = (fs j).card → i = j) i j h2
theorem T_surj : Function.Surjective T := by
  rintro ⟨H, hH⟩
  suffices h : ∃ k, ∀ g, g ∈ fs k ↔ g ∈ H by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, Subtype.ext (Subgroup.ext hk)⟩
  have h0 : (a 0 : Q) ∈ H := H.one_mem
  have up : (a 1 : Q) ∈ H → ∀ i : ZMod 6, (a i : Q) ∈ H := by
    intro h i
    have : (a i : Q) = a 1 ^ i.val := (by decide +kernel : ∀ i : ZMod 6, (a i : Q) = a 1 ^ i.val) i
    rw [this]; exact H.pow_mem h _
  by_cases hx : ∃ i, (xa i : Q) ∈ H
  · obtain ⟨i, hi⟩ := hx
    have h1 : (a 1 : Q) ∈ H := by
      obtain ⟨u, hu⟩ := (by decide +kernel : ∀ i : ZMod 6, ∃ u : Q, u * xa i * u⁻¹ * xa i = a 1) i
      rw [← hu]; exact H.mul_mem (hH.conj_mem _ hi u) hi
    refine ⟨4, fun g => ⟨fun _ => ?_, fun _ => (by decide +kernel : ∀ g, g ∈ fs 4) g⟩⟩
    cases g with
    | a j => exact up h1 j
    | xa j =>
      obtain ⟨m, hm⟩ := (by decide +kernel : ∀ i j : ZMod 6, ∃ m : ZMod 6, (xa i : Q) * a m = xa j) i j
      rw [← hm]; exact H.mul_mem hi (up h1 m)
  push Not at hx
  have hxf : ∀ k : Fin 5, k ≠ 4 → ∀ j, (xa j : Q) ∉ fs k := by decide +kernel
  by_cases h1 : (a 1 : Q) ∈ H
  · refine ⟨3, fun g => ?_⟩
    cases g with
    | a j => exact ⟨fun _ => up h1 j, fun _ => (by decide +kernel : ∀ j, (a j : Q) ∈ fs 3) j⟩
    | xa j => exact ⟨fun h => absurd h (hxf 3 (by decide) j), fun h => absurd h (hx j)⟩
  have h5 : (a 5 : Q) ∉ H := fun h => h1 ((by decide +kernel : (a 5 : Q)⁻¹ = a 1) ▸ H.inv_mem h)
  have h24 : (a 2 : Q) ∈ H → (a 4 : Q) ∈ H := fun h =>
    (by decide +kernel : (a 2 : Q)⁻¹ = a 4) ▸ H.inv_mem h
  have h42 : (a 4 : Q) ∈ H → (a 2 : Q) ∈ H := fun h =>
    (by decide +kernel : (a 4 : Q)⁻¹ = a 2) ▸ H.inv_mem h
  have h23 : (a 2 : Q) ∈ H → (a 3 : Q) ∉ H := fun h h3 =>
    h5 ((by decide +kernel : (a 2 : Q) * a 3 = a 5) ▸ H.mul_mem h h3)
  have fin : ∀ k : Fin 5, k ≠ 4 → ((a 0 : Q) ∈ fs k ↔ (a 0 : Q) ∈ H) → ((a 1 : Q) ∈ fs k ↔ (a 1 : Q) ∈ H) →
      ((a 2 : Q) ∈ fs k ↔ (a 2 : Q) ∈ H) → ((a 3 : Q) ∈ fs k ↔ (a 3 : Q) ∈ H) →
      ((a 4 : Q) ∈ fs k ↔ (a 4 : Q) ∈ H) → ((a 5 : Q) ∈ fs k ↔ (a 5 : Q) ∈ H) →
      ∃ k, ∀ g, g ∈ fs k ↔ g ∈ H := by
    intro k hk e0 e1 e2 e3 e4 e5
    refine ⟨k, fun g => ?_⟩
    cases g with
    | a j =>
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 :=
        (by decide +kernel : ∀ j : ZMod 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) j
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    | xa j => exact ⟨fun h => absurd h (hxf k hk j), fun h => absurd h (hx j)⟩
  have yes : ∀ {k : Fin 5} {g : Q}, g ∈ fs k → g ∈ H → (g ∈ fs k ↔ g ∈ H) := fun p q => iff_of_true p q
  have no : ∀ {k : Fin 5} {g : Q}, g ∉ fs k → g ∉ H → (g ∈ fs k ↔ g ∈ H) := fun p q => iff_of_false p q
  by_cases h2 : (a 2 : Q) ∈ H
  · exact fin 2 (by decide) (yes (by decide +kernel) h0) (no (by decide +kernel) h1)
      (yes (by decide +kernel) h2) (no (by decide +kernel) (h23 h2))
      (yes (by decide +kernel) (h24 h2)) (no (by decide +kernel) h5)
  have h4 : (a 4 : Q) ∉ H := fun h => h2 (h42 h)
  by_cases h3 : (a 3 : Q) ∈ H
  · exact fin 1 (by decide) (yes (by decide +kernel) h0) (no (by decide +kernel) h1)
      (no (by decide +kernel) h2) (yes (by decide +kernel) h3)
      (no (by decide +kernel) h4) (no (by decide +kernel) h5)
  · exact fin 0 (by decide) (yes (by decide +kernel) h0) (no (by decide +kernel) h1)
      (no (by decide +kernel) h2) (no (by decide +kernel) h3)
      (no (by decide +kernel) h4) (no (by decide +kernel) h5)
theorem solution : type_of% @LeinsterGroup.exists_nonabelian_leinster_group := by
  classical
  refine ⟨Q, inferInstance, inferInstance, ?_, ?_⟩
  · unfold LeinsterGroup.IsLeinster
    rw [← Function.Bijective.sum_comp ⟨T_inj, T_surj⟩ (fun H => Nat.card H.1)]
    have : ∀ k, Nat.card (T k).1 = (fs k).card := card_S
    simp only [this]
    decide +kernel
  · exact (by decide +kernel : ¬ ∀ x y : Q, x * y = y * x)
end Submission
