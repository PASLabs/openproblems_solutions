import FormalConjectures.ErdosProblems.«1069»
namespace Submission
open EuclideanGeometry

noncomputable def pt (a b : ℝ) : ℝ² := !₂[a, b]

noncomputable def H (j : ℝ) : AffineSubspace ℝ ℝ² := affineSpan ℝ {pt 0 j, pt 1 j}

noncomputable def V (i : ℝ) : AffineSubspace ℝ ℝ² := affineSpan ℝ {pt i 0, pt i 1}

lemma pt0 (a b : ℝ) : pt a b 0 = a := by simp [pt]
lemma pt1 (a b : ℝ) : pt a b 1 = b := by simp [pt]

lemma pt_inj {a b c d : ℝ} (h : pt a b = pt c d) : a = c ∧ b = d := by
  constructor
  · have := congrArg (fun p : ℝ² => p 0) h; simpa [pt0] using this
  · have := congrArg (fun p : ℝ² => p 1) h; simpa [pt1] using this

lemma memH (a j : ℝ) : pt a j ∈ H j := by
  rw [H, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨a, ?_⟩
  ext i
  fin_cases i <;> simp [pt, AffineMap.lineMap_apply]

lemma memV (i b : ℝ) : pt i b ∈ V i := by
  rw [V, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨b, ?_⟩
  ext k
  fin_cases k <;> simp [pt, AffineMap.lineMap_apply]

lemma onH {j : ℝ} {p : ℝ²} (h : p ∈ H j) : p 1 = j := by
  rw [H, mem_affineSpan_pair_iff_exists_lineMap_eq] at h
  obtain ⟨r, rfl⟩ := h
  simp [pt, AffineMap.lineMap_apply]

lemma onV {i : ℝ} {p : ℝ²} (h : p ∈ V i) : p 0 = i := by
  rw [V, mem_affineSpan_pair_iff_exists_lineMap_eq] at h
  obtain ⟨r, rfl⟩ := h
  simp [pt, AffineMap.lineMap_apply]

lemma lineH (j : ℝ) : IsLine (H j) := by
  unfold IsLine H
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton]
  intro h
  have := congrArg (fun p : ℝ² => p 0) h
  simp [pt] at this

lemma lineV (i : ℝ) : IsLine (V i) := by
  unfold IsLine V
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton]
  intro h
  have := congrArg (fun p : ℝ² => p 1) h
  simp [pt] at this

noncomputable def Lf (m k : ℕ) : AffineSubspace ℝ ℝ² :=
  if k < m then H k else V ((k - m : ℕ) : ℝ)

theorem solution : type_of% @Erdos1069.erdos_1069.variants.lattice := by
  intro m hm
  classical
  have hinj : Function.Injective (fun p : ℕ × ℕ => pt p.1 p.2) := by
    intro p q h
    obtain ⟨h1, h2⟩ := pt_inj h
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  set s : Finset ℝ² := ((Finset.range m) ×ˢ (Finset.range m)).image (fun p : ℕ × ℕ => pt p.1 p.2)
    with hs
  have hmem : ∀ a b, a < m → b < m → pt a b ∈ s := fun a b ha hb =>
    Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2
      ⟨Finset.mem_range.2 ha, Finset.mem_range.2 hb⟩, rfl⟩
  refine ⟨s, by rw [Finset.card_image_of_injective _ hinj, Finset.card_product,
    Finset.card_range, sq], ?_⟩
  have hcount : ∀ (L : AffineSubspace ℝ ℝ²) (f : ℕ → ℝ²), Function.Injective f →
      (∀ a < m, f a ∈ s ∧ f a ∈ L) → m ≤ ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard := by
    intro L f hf hfa
    have hsub : (((Finset.range m).image f : Finset ℝ²) : Set ℝ²) ⊆ (s : Set ℝ²) ∩ L := by
      intro p hp
      rw [Finset.coe_image, Set.mem_image] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      have := hfa a (Finset.mem_range.1 ha)
      exact ⟨this.1, this.2⟩
    have := Set.ncard_le_ncard hsub (s.finite_toSet.inter_of_left _)
    rwa [Set.ncard_coe_finset, Finset.card_image_of_injective _ hf, Finset.card_range] at this
  have hrich : ∀ k < 2 * m, Lf m k ∈ Erdos1069.richLines s m := by
    intro k hk
    unfold Lf
    split_ifs with h
    · refine ⟨lineH _, hcount _ (fun a => pt a k) ?_ ?_⟩
      · intro a b hab; exact_mod_cast (pt_inj hab).1
      · intro a ha; exact ⟨hmem a k ha h, memH _ _⟩
    · refine ⟨lineV _, hcount _ (fun b => pt ((k - m : ℕ) : ℝ) b) ?_ ?_⟩
      · intro a b hab; exact_mod_cast (pt_inj hab).2
      · intro b hb; exact ⟨hmem (k - m) b (by omega) hb, memV _ _⟩
  have hLinj : Set.InjOn (Lf m) ↑(Finset.range (2 * m)) := by
    intro k1 hk1 k2 hk2 h
    rw [Finset.coe_range, Set.mem_Iio] at hk1 hk2
    unfold Lf at h
    split_ifs at h with h1 h2 h2
    · have := onH (h ▸ memH 0 (k1 : ℝ))
      rw [pt1] at this
      exact Nat.cast_injective (R := ℝ) this
    · have e0 := onV (h ▸ memH 0 (k1 : ℝ))
      have e1 := onV (h ▸ memH 1 (k1 : ℝ))
      rw [pt0] at e0 e1
      linarith
    · have e0 := onH (h ▸ memV ((k1 - m : ℕ) : ℝ) 0)
      have e1 := onH (h ▸ memV ((k1 - m : ℕ) : ℝ) 1)
      rw [pt1] at e0 e1
      linarith
    · have := onV (h ▸ memV ((k1 - m : ℕ) : ℝ) 0)
      rw [pt0] at this
      have : k1 - m = k2 - m := Nat.cast_injective (R := ℝ) this
      omega
  have hsub : (((Finset.range (2 * m)).image (Lf m) : Finset _) : Set (AffineSubspace ℝ ℝ²)) ⊆
      Erdos1069.richLines s m := by
    intro L hL
    rw [Finset.coe_image, Set.mem_image] at hL
    obtain ⟨k, hk, rfl⟩ := hL
    exact hrich k (by simpa using hk)
  have := Set.ncard_le_ncard hsub (Erdos1069.richLines_finite s hm)
  rwa [Set.ncard_coe_finset, Finset.card_image_of_injOn hLinj, Finset.card_range] at this
end Submission
