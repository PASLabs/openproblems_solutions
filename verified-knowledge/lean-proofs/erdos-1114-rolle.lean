import FormalConjectures.ErdosProblems.«1114»
namespace Submission
open Polynomial

lemma same_k {a d y : ℝ} (hd : 0 < d) {k l : ℕ}
    (h1 : y ∈ Set.Ioo (a + d * k) (a + d * (k + 1)))
    (h2 : y ∈ Set.Ioo (a + d * l) (a + d * (l + 1))) : k = l := by
  rcases lt_trichotomy k l with h | h | h
  · have : ((k : ℝ) + 1) ≤ l := by exact_mod_cast h
    have := h1.2; have := h2.1; nlinarith
  · exact h
  · have : ((l : ℝ) + 1) ≤ k := by exact_mod_cast h
    have := h1.1; have := h2.2; nlinarith

theorem solution : type_of% @Erdos1114.erdos_1114.variants.rolle := by
  intro N a d hd f hdegree hroots
  classical
  have hf0 : derivative f ≠ 0 := by
    intro h
    have := natDegree_eq_zero_of_derivative_eq_zero h
    omega
  have hrl : ∀ k, k < N → ∃ x ∈ Set.Ioo (a + d * k) (a + d * (k + 1)),
      (derivative f).IsRoot x := by
    intro k hk
    have hlt : a + d * k < a + d * (k + 1) := by nlinarith
    obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hlt (f.continuous.continuousOn)
      (by rw [hroots k (by omega)]; exact_mod_cast (hroots (k + 1) (by omega)).symm)
    exact ⟨c, hc, by rw [IsRoot.def, ← Polynomial.deriv]; exact hdc⟩
  let g : ℕ → ℝ := fun k => if h : k < N then Classical.choose (hrl k h) else 0
  have hg : ∀ k (h : k < N), g k ∈ Set.Ioo (a + d * k) (a + d * (k + 1)) ∧
      (derivative f).IsRoot (g k) := by
    intro k h
    simp only [g, dif_pos h]
    exact Classical.choose_spec (hrl k h)
  set S := (derivative f).roots.toFinset with hS
  have hSc : S.card ≤ N := by
    calc S.card ≤ (derivative f).roots.card := Multiset.toFinset_card_le _
      _ ≤ (derivative f).natDegree := card_roots' _
      _ ≤ f.natDegree - 1 := natDegree_derivative_le f
      _ = N := by omega
  have hmem : ∀ x, x ∈ S ↔ (derivative f).IsRoot x := by
    intro x
    rw [hS, Multiset.mem_toFinset, mem_roots hf0]
  set T := (Finset.range N).image g with hT
  have hTS : T ⊆ S := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hk
    exact (hmem _).mpr (hg k hk).2
  have hTc : T.card = N := by
    rw [hT, Finset.card_image_of_injOn, Finset.card_range]
    intro k hk l hl hkl
    rw [Finset.coe_range, Set.mem_Iio] at hk hl
    have h1 := (hg k hk).1
    have h2 := (hg l hl).1
    rw [hkl] at h1
    exact same_k hd h1 h2
  have hTeq : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
  refine ⟨fun k hk => ⟨g k, hg k hk, ?_⟩, fun x hx => ?_⟩
  · rintro y ⟨hy1, hy2⟩
    have hyT : y ∈ T := by rw [hTeq]; exact (hmem y).mpr hy2
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hyT
    rw [Finset.mem_range] at hl
    have := same_k hd hy1 (hg l hl).1
    subst this
    rfl
  · have hxT : x ∈ T := by rw [hTeq]; exact (hmem x).mpr hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hxT
    rw [Finset.mem_range] at hl
    exact ⟨l, hl, (hg l hl).1⟩
end Submission
