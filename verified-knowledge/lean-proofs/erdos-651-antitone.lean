import FormalConjectures.ErdosProblems.«651»
namespace Submission

open Erdos651
open scoped Classical EuclideanGeometry

private lemma hypergraph_ramsey {α : Type*} [DecidableEq α] :
    ∀ r a b : ℕ, ∃ N : ℕ, ∀ X : Finset α, N ≤ X.card →
      ∀ P : Finset α → Prop,
        (∃ A ⊆ X, A.card = a ∧ ∀ S ⊆ A, S.card = r → P S) ∨
        (∃ B ⊆ X, B.card = b ∧ ∀ S ⊆ B, S.card = r → ¬ P S) := by
  intro r
  induction r with
  | zero =>
    intro a b
    refine ⟨max a b, fun X hX P => ?_⟩
    by_cases hP : P ∅
    · obtain ⟨A, hAX, hAcard⟩ := Finset.exists_subset_card_eq (le_trans (le_max_left a b) hX)
      exact Or.inl ⟨A, hAX, hAcard, fun S _ hS => by rw [Finset.card_eq_zero.mp hS]; exact hP⟩
    · obtain ⟨B, hBX, hBcard⟩ := Finset.exists_subset_card_eq (le_trans (le_max_right a b) hX)
      exact Or.inr ⟨B, hBX, hBcard, fun S _ hS => by rw [Finset.card_eq_zero.mp hS]; exact hP⟩
  | succ r ihr =>
    have hsum : ∀ s a b : ℕ, a + b ≤ s → ∃ N : ℕ, ∀ X : Finset α, N ≤ X.card →
        ∀ P : Finset α → Prop,
          (∃ A ⊆ X, A.card = a ∧ ∀ S ⊆ A, S.card = r + 1 → P S) ∨
          (∃ B ⊆ X, B.card = b ∧ ∀ S ⊆ B, S.card = r + 1 → ¬ P S) := by
      intro s
      induction s with
      | zero =>
        intro a b hab
        have ha : a = 0 := by omega
        subst ha
        refine ⟨0, fun X _ _ => Or.inl ⟨∅, Finset.empty_subset X, rfl, fun S hS hSc => by
          have := Finset.card_le_card hS
          rw [Finset.card_empty] at this
          omega⟩⟩
      | succ s ihs =>
        intro a b hab
        rcases Nat.lt_or_ge a (r + 1) with ha | ha
        · refine ⟨a, fun X hX _ => ?_⟩
          obtain ⟨A, hAX, hAcard⟩ := Finset.exists_subset_card_eq hX
          refine Or.inl ⟨A, hAX, hAcard, fun S hSA hSc => ?_⟩
          have := Finset.card_le_card hSA
          omega
        rcases Nat.lt_or_ge b (r + 1) with hb | hb
        · refine ⟨b, fun X hX _ => ?_⟩
          obtain ⟨B, hBX, hBcard⟩ := Finset.exists_subset_card_eq hX
          refine Or.inr ⟨B, hBX, hBcard, fun S hSB hSc => ?_⟩
          have := Finset.card_le_card hSB
          omega
        rcases eq_or_lt_of_le ha with rfl | ha'
        · refine ⟨b, fun X hX P => ?_⟩
          by_cases hP : ∃ S ⊆ X, S.card = r + 1 ∧ P S
          · obtain ⟨S, hSX, hSc, hPS⟩ := hP
            refine Or.inl ⟨S, hSX, hSc, fun S' hS'S hS'c => ?_⟩
            have heq : S' = S := Finset.eq_of_subset_of_card_le hS'S (by omega)
            rwa [heq]
          · push_neg at hP
            obtain ⟨B, hBX, hBcard⟩ := Finset.exists_subset_card_eq hX
            exact Or.inr ⟨B, hBX, hBcard, fun S hSB hSc => hP S (hSB.trans hBX) hSc⟩
        rcases eq_or_lt_of_le hb with rfl | hb'
        · refine ⟨a, fun X hX P => ?_⟩
          by_cases hP : ∃ S ⊆ X, S.card = r + 1 ∧ ¬ P S
          · obtain ⟨S, hSX, hSc, hPS⟩ := hP
            refine Or.inr ⟨S, hSX, hSc, fun S' hS'S hS'c => ?_⟩
            have heq : S' = S := Finset.eq_of_subset_of_card_le hS'S (by omega)
            rwa [heq]
          · push_neg at hP
            obtain ⟨A, hAX, hAcard⟩ := Finset.exists_subset_card_eq hX
            exact Or.inl ⟨A, hAX, hAcard, fun S hSA hSc => hP S (hSA.trans hAX) hSc⟩
        obtain ⟨m, hm⟩ := ihs (a - 1) b (by omega)
        obtain ⟨M, hM⟩ := ihs a (b - 1) (by omega)
        obtain ⟨N', hN'⟩ := ihr m M
        refine ⟨N' + 1, fun X hX P => ?_⟩
        have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x, hxX⟩ := hXne
        have hX'card : N' ≤ (X.erase x).card := by
          rw [Finset.card_erase_of_mem hxX]
          omega
        rcases hN' (X.erase x) hX'card (fun T => P (insert x T)) with
          ⟨A', hA'X, hA'card, hA'P⟩ | ⟨B', hB'X, hB'card, hB'P⟩
        · rcases hm A' (by omega) P with
            ⟨A2, hA2A', hA2card, hA2P⟩ | ⟨B, hBA', hBcard, hBP⟩
          · have hxA2 : x ∉ A2 := fun hx => (Finset.ne_of_mem_erase (hA'X (hA2A' hx))) rfl
            refine Or.inl ⟨insert x A2, Finset.insert_subset_iff.mpr ⟨hxX,
              hA2A'.trans (hA'X.trans (Finset.erase_subset x X))⟩, ?_, ?_⟩
            · simp [hxA2, hA2card]; omega
            · intro S hSA hSc
              by_cases hxS : x ∈ S
              · have hSe : S.erase x ⊆ A2 := by
                  intro z hz
                  have hzS := Finset.mem_erase.mp hz
                  exact (Finset.mem_insert.mp (hSA hzS.2)).resolve_left hzS.1
                have hSec : (S.erase x).card = r := by
                  rw [Finset.card_erase_of_mem hxS, hSc]; omega
                have hPx := hA'P (S.erase x) (hSe.trans hA2A') hSec
                rwa [Finset.insert_erase hxS] at hPx
              · have hSA2 : S ⊆ A2 := fun z hz =>
                  (Finset.mem_insert.mp (hSA hz)).resolve_left (fun hzx => hxS (hzx ▸ hz))
                exact hA2P S hSA2 hSc
          · exact Or.inr ⟨B, hBA'.trans (hA'X.trans (Finset.erase_subset x X)), hBcard, hBP⟩
        · rcases hM B' (by omega) P with
            ⟨A, hAB', hAcard, hAP⟩ | ⟨B2, hB2B', hB2card, hB2P⟩
          · exact Or.inl ⟨A, hAB'.trans (hB'X.trans (Finset.erase_subset x X)), hAcard, hAP⟩
          · have hxB2 : x ∉ B2 := fun hx => (Finset.ne_of_mem_erase (hB'X (hB2B' hx))) rfl
            refine Or.inr ⟨insert x B2, Finset.insert_subset_iff.mpr ⟨hxX,
              hB2B'.trans (hB'X.trans (Finset.erase_subset x X))⟩, ?_, ?_⟩
            · simp [hxB2, hB2card]; omega
            · intro S hSB hSc
              by_cases hxS : x ∈ S
              · have hSe : S.erase x ⊆ B2 := by
                  intro z hz
                  have hzS := Finset.mem_erase.mp hz
                  exact (Finset.mem_insert.mp (hSB hzS.2)).resolve_left hzS.1
                have hSec : (S.erase x).card = r := by
                  rw [Finset.card_erase_of_mem hxS, hSc]; omega
                have hPx := hB'P (S.erase x) (hSe.trans hB2B') hSec
                rwa [Finset.insert_erase hxS] at hPx
              · have hSB2 : S ⊆ B2 := fun z hz =>
                  (Finset.mem_insert.mp (hSB hz)).resolve_left (fun hzx => hxS (hzx ▸ hz))
                exact hB2P S hSB2 hSc
    exact fun a b => hsum (a + b) a b le_rfl

private lemma convexIndependent_coe_iff {E : Type*} [DecidableEq E] [AddCommGroup E] [Module ℝ E]
    (Y : Finset E) :
    ConvexIndependent ℝ ((↑) : ↥(Y : Set E) → E) ↔
      ∀ x ∈ Y, x ∉ convexHull ℝ ((Y.erase x : Finset E) : Set E) := by
  constructor
  · intro h x hxY hxmem
    let s : Set ↥(Y : Set E) := {y | (y : E) ≠ x}
    have himg : ((Y.erase x : Finset E) : Set E) ⊆ Set.image (↑) s := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_erase] at hz
      exact ⟨⟨z, hz.2⟩, hz.1, rfl⟩
    have hmem : (⟨x, hxY⟩ : ↥(Y : Set E)).1 ∈ convexHull ℝ (Set.image (↑) s) :=
      convexHull_mono himg hxmem
    have hxs := h s ⟨x, hxY⟩ hmem
    exact hxs rfl
  · intro h s x hxmem
    by_contra hxs
    have himg : Set.image (↑) s ⊆ ((Y.erase (x : E) : Finset E) : Set E) := by
      rintro z ⟨y, hys, rfl⟩
      rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun hyx => hxs ?_, y.2⟩
      rwa [Subtype.ext hyx] at hys
    exact h x.1 x.2 (convexHull_mono himg hxmem)

private lemma convexIndependent_subset {E : Type*} [DecidableEq E] [AddCommGroup E] [Module ℝ E]
    {Y₁ Y₂ : Finset E} (hY : Y₁ ⊆ Y₂)
    (hconv : ConvexIndependent ℝ ((↑) : ↥(Y₂ : Set E) → E)) :
    ConvexIndependent ℝ ((↑) : ↥(Y₁ : Set E) → E) := by
  rw [convexIndependent_coe_iff] at hconv ⊢
  intro x hxY₁ hxmem
  have hsub : ((Y₁.erase x : Finset E) : Set E) ⊆ ((Y₂.erase x : Finset E) : Set E) := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_erase] at hz ⊢
    exact ⟨hz.1, hY hz.2⟩
  exact hconv x (hY hxY₁) (convexHull_mono hsub hxmem)

private lemma finset_mem_convexHull_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset E} {x : E} :
    x ∈ convexHull ℝ (s : Set E) ↔
      ∃ w : E → ℝ, (∀ y ∈ s, 0 ≤ w y) ∧ (∑ y ∈ s, w y = 1) ∧ (∑ y ∈ s, w y • y = x) := by
  rw [Finset.mem_convexHull]
  refine ⟨fun ⟨w, hw0, hw1, hcm⟩ => ⟨w, hw0, hw1, ?_⟩, fun ⟨w, hw0, hw1, hsum⟩ => ⟨w, hw0, hw1, ?_⟩⟩
  · simpa [Finset.centerMass, hw1] using hcm
  · simpa [Finset.centerMass, hw1] using hsum

private lemma affineIndependent_coe_sum_zero {E : Type*} [DecidableEq E] [AddCommGroup E] [Module ℝ E]
    {Y : Finset E} (hY : AffineIndependent ℝ ((↑) : ↥(Y : Set E) → E))
    (w : E → ℝ) (hw1 : ∑ y ∈ Y, w y = 0) (hw2 : ∑ y ∈ Y, w y • y = 0) :
    ∀ y ∈ Y, w y = 0 := by
  intro y hyY
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ
    ((↑) : ↥(Y : Set E) → E) ⟨y, hyY⟩).mp hY
  let g : {x : ↥(Y : Set E) // x ≠ ⟨y, hyY⟩} → ℝ := fun i => w i.1.1
  have hsum_erase : ∑ i : {x : ↥(Y : Set E) // x ≠ ⟨y, hyY⟩}, g i • ((i.1 : E) -ᵥ y) = 0 := by
    have htotal : ∑ x : ↥(Y : Set E), w x.1 • ((x : E) -ᵥ y) = 0 := by
      rw [← Finset.sum_subtype Y (p := fun z => z ∈ (Y : Set E))
        (fun _ => Finset.mem_coe.symm) (fun z => w z • (z -ᵥ y))]
      simp only [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, hw2,
        zero_smul, sub_self]
    have hsplit := Fintype.sum_subtype_add_sum_subtype
      (fun x : ↥(Y : Set E) => x ≠ ⟨y, hyY⟩)
      (fun x : ↥(Y : Set E) => w x.1 • ((x : E) -ᵥ y))
    have hrest : ∑ i : {x : ↥(Y : Set E) // ¬ x ≠ ⟨y, hyY⟩},
        w i.1.1 • ((i.1 : E) -ᵥ y) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi : i.1 = ⟨y, hyY⟩ := not_not.mp i.2
      rw [hi]
      simp
    rw [hrest, add_zero] at hsplit
    exact hsplit.trans htotal
  have hg0 := (Fintype.linearIndependent_iff.mp hlin) g hsum_erase
  have hy_erase : ∀ z ∈ Y.erase y, w z = 0 := by
    intro z hz
    rw [Finset.mem_erase] at hz
    have hne : (⟨z, hz.2⟩ : ↥(Y : Set E)) ≠ ⟨y, hyY⟩ := fun h => hz.1 (congr_arg Subtype.val h)
    exact hg0 ⟨⟨z, hz.2⟩, hne⟩
  have hadd := Finset.add_sum_erase Y w hyY
  rw [Finset.sum_eq_zero hy_erase, add_zero] at hadd
  exact hadd.trans hw1

private lemma affineIndependent_implies_convexIndependent {E : Type*} [DecidableEq E]
    [AddCommGroup E] [Module ℝ E]
    {Y : Finset E} (hY : AffineIndependent ℝ ((↑) : ↥(Y : Set E) → E)) :
    ConvexIndependent ℝ ((↑) : ↥(Y : Set E) → E) := by
  rw [convexIndependent_coe_iff]
  intro x hxY hxmem
  rw [finset_mem_convexHull_iff] at hxmem
  obtain ⟨w, _, hw1, hw2⟩ := hxmem
  let w' : E → ℝ := fun z => if z = x then -1 else w z
  have hw'1 : ∑ z ∈ Y, w' z = 0 := by
    rw [← Finset.add_sum_erase Y w' hxY]
    have h1 : w' x = -1 := if_pos rfl
    have h2 : ∑ z ∈ Y.erase x, w' z = ∑ z ∈ Y.erase x, w z :=
      Finset.sum_congr rfl fun z hz => if_neg (Finset.ne_of_mem_erase hz)
    rw [h1, h2, hw1]
    ring
  have hw'2 : ∑ z ∈ Y, w' z • z = 0 := by
    rw [← Finset.add_sum_erase Y (fun z => w' z • z) hxY]
    have h1 : w' x • x = -x := by simp [w']
    have h2 : ∑ z ∈ Y.erase x, w' z • z = ∑ z ∈ Y.erase x, w z • z :=
      Finset.sum_congr rfl fun z hz => by dsimp only [w']; rw [if_neg (Finset.ne_of_mem_erase hz)]
    rw [h1, h2, hw2]
    abel
  have h0 := affineIndependent_coe_sum_zero hY w' hw'1 hw'2 x hxY
  simp [w'] at h0

private lemma card_subtype_ne_coe {E : Type*} [DecidableEq E] (S : Finset E) {s₀ : E}
    (hs₀ : s₀ ∈ S) :
    Fintype.card {x : ↥(S : Set E) // x ≠ ⟨s₀, hs₀⟩} = S.card - 1 := by
  let e : {x : ↥(S : Set E) // x ≠ ⟨s₀, hs₀⟩} ≃ ↥(S.erase s₀) :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩,
        fun h => (Finset.mem_erase.mp y.2).1 (congr_arg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem hs₀]

private lemma caratheodory_finset {k : ℕ} :
    ∀ n : ℕ, ∀ S : Finset (ℝ^k), S.card ≤ n → ∀ y : ℝ^k,
      y ∈ convexHull ℝ (S : Set (ℝ^k)) →
      ∃ T ⊆ S, T.card ≤ k + 1 ∧ y ∈ convexHull ℝ (T : Set (ℝ^k)) := by
  intro n
  induction n with
  | zero =>
    intro S hS y hy
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨∅, Finset.empty_subset S, by simp, hSe ▸ hy⟩
  | succ n ihn =>
    intro S hS y hy
    rcases le_or_gt S.card (k + 1) with hcard | hcard
    · exact ⟨S, Finset.Subset.rfl, hcard, hy⟩
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s₀, hs₀⟩ := hSne
      have hnotlin : ¬ LinearIndependent ℝ
          (fun i : {x : ↥(S : Set (ℝ^k)) // x ≠ ⟨s₀, hs₀⟩} => (i.1 : ℝ^k) -ᵥ s₀) := by
        intro hlin
        have hle := hlin.fintype_card_le_finrank
        rw [finrank_euclideanSpace_fin, card_subtype_ne_coe S hs₀] at hle
        omega
      rw [Fintype.linearIndependent_iff] at hnotlin
      push_neg at hnotlin
      obtain ⟨g, hgsum, i₀, hi₀⟩ := hnotlin
      let c : ℝ^k → ℝ := fun x =>
        if h : x = s₀ then - ∑ i, g i
        else if hx : x ∈ S then g ⟨⟨x, hx⟩, fun he => h (congr_arg Subtype.val he)⟩
        else 0
      have hcsum : ∑ x ∈ S, c x = 0 := by
        rw [Finset.sum_subtype S (p := fun x => x ∈ (S : Set (ℝ^k)))
          (fun _ => Finset.mem_coe.symm) c]
        have hsplit := Fintype.sum_subtype_add_sum_subtype
          (fun x : ↥(S : Set (ℝ^k)) => x ≠ ⟨s₀, hs₀⟩) (fun x => c x.1)
        have h1 : ∑ i : {x : ↥(S : Set (ℝ^k)) // x ≠ ⟨s₀, hs₀⟩}, c i.1.1 = ∑ i, g i := by
          apply Finset.sum_congr rfl
          intro i _
          have hne : i.1.1 ≠ s₀ := fun h => i.2 (Subtype.ext h)
          simp [c, hne, i.1.2]
        have h2 : ∑ i : {x : ↥(S : Set (ℝ^k)) // ¬ x ≠ ⟨s₀, hs₀⟩}, c i.1.1 = - ∑ i, g i := by
          have hu : (Finset.univ : Finset {x : ↥(S : Set (ℝ^k)) // ¬ x ≠ ⟨s₀, hs₀⟩}) =
              {⟨⟨s₀, hs₀⟩, not_not.mpr rfl⟩} := by
            ext i
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Subtype.ext (not_not.mp i.2)
          rw [hu, Finset.sum_singleton]
          simp [c]
        rw [← hsplit, h1, h2]
        ring
      have hcwsum : ∑ x ∈ S, c x • x = 0 := by
        have hvsub : ∑ x ∈ S, c x • (x -ᵥ s₀) = 0 := by
          rw [Finset.sum_subtype S (p := fun x => x ∈ (S : Set (ℝ^k)))
            (fun _ => Finset.mem_coe.symm) (fun x => c x • (x -ᵥ s₀))]
          have hsplit := Fintype.sum_subtype_add_sum_subtype
            (fun x : ↥(S : Set (ℝ^k)) => x ≠ ⟨s₀, hs₀⟩) (fun x => c x.1 • ((x : ℝ^k) -ᵥ s₀))
          have h1 : ∑ i : {x : ↥(S : Set (ℝ^k)) // x ≠ ⟨s₀, hs₀⟩}, c i.1.1 • ((i.1 : ℝ^k) -ᵥ s₀) =
              ∑ i, g i • ((i.1 : ℝ^k) -ᵥ s₀) := by
            apply Finset.sum_congr rfl
            intro i _
            have hne : i.1.1 ≠ s₀ := fun h => i.2 (Subtype.ext h)
            simp [c, hne, i.1.2]
          have h2 : ∑ i : {x : ↥(S : Set (ℝ^k)) // ¬ x ≠ ⟨s₀, hs₀⟩},
              c i.1.1 • ((i.1 : ℝ^k) -ᵥ s₀) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            have hi : i.1 = ⟨s₀, hs₀⟩ := not_not.mp i.2
            rw [hi]
            simp
          rw [← hsplit, h1, h2, add_zero]
          exact hgsum
        simp only [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcsum,
          zero_smul, sub_zero] at hvsub
        exact hvsub
      have hcpos : ∃ x ∈ S, 0 < c x := by
        by_contra hneg
        push_neg at hneg
        have hall := (Finset.sum_eq_zero_iff_of_nonpos hneg).mp hcsum
        have hne : i₀.1.1 ≠ s₀ := fun h => i₀.2 (Subtype.ext h)
        have hc0 : c i₀.1.1 = g i₀ := by simp [c, hne, i₀.1.2]
        exact hi₀ (hc0 ▸ hall i₀.1.1 i₀.1.2)
      let Spos := S.filter (fun x => 0 < c x)
      have hSpos : Spos.Nonempty := by
        obtain ⟨x, hxS, hcx⟩ := hcpos
        exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hcx⟩⟩
      rw [finset_mem_convexHull_iff] at hy
      obtain ⟨w, hw0, hw1, hw2⟩ := hy
      obtain ⟨s₁, hs₁mem, hs₁min⟩ := Finset.exists_min_image Spos (fun x => w x / c x) hSpos
      have hs₁S : s₁ ∈ S := (Finset.mem_filter.mp hs₁mem).1
      have hcs₁ : 0 < c s₁ := (Finset.mem_filter.mp hs₁mem).2
      let t : ℝ := w s₁ / c s₁
      have ht0 : 0 ≤ t := div_nonneg (hw0 s₁ hs₁S) (le_of_lt hcs₁)
      let w' : ℝ^k → ℝ := fun x => w x - t * c x
      have hw's₁ : w' s₁ = 0 := by
        simp only [w', t]
        rw [div_mul_cancel₀ _ (ne_of_gt hcs₁), sub_self]
      have hw'0 : ∀ x ∈ S.erase s₁, 0 ≤ w' x := by
        intro x hx
        have hxS := (Finset.mem_erase.mp hx).2
        by_cases hcx : 0 < c x
        · have hxpos : x ∈ Spos := Finset.mem_filter.mpr ⟨hxS, hcx⟩
          have hle := hs₁min x hxpos
          have hmul : t * c x ≤ (w x / c x) * c x := mul_le_mul_of_nonneg_right hle (le_of_lt hcx)
          rw [div_mul_cancel₀ _ (ne_of_gt hcx)] at hmul
          linarith [show w' x = w x - t * c x from rfl]
        · push_neg at hcx
          have : t * c x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hcx
          linarith [hw0 x hxS, show w' x = w x - t * c x from rfl]
      have hw'1 : ∑ x ∈ S.erase s₁, w' x = 1 := by
        have hadd := Finset.add_sum_erase S w' hs₁S
        rw [hw's₁, zero_add] at hadd
        rw [hadd]
        simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hcsum, mul_zero, sub_zero]
      have hw'2 : ∑ x ∈ S.erase s₁, w' x • x = y := by
        have hadd := Finset.add_sum_erase S (fun x => w' x • x) hs₁S
        rw [hw's₁, zero_smul, zero_add] at hadd
        rw [hadd]
        have hsum_eq : ∑ x ∈ S, (w x - t * c x) • x =
            ∑ x ∈ S, w x • x - t • ∑ x ∈ S, c x • x := by
          simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, Finset.smul_sum]
        change ∑ x ∈ S, (w x - t * c x) • x = y
        rw [hsum_eq, hw2, hcwsum, smul_zero, sub_zero]
      have hy' : y ∈ convexHull ℝ ((S.erase s₁ : Finset (ℝ^k)) : Set (ℝ^k)) :=
        finset_mem_convexHull_iff.mpr ⟨w', hw'0, hw'1, hw'2⟩
      have hcard' : (S.erase s₁).card ≤ n := by
        rw [Finset.card_erase_of_mem hs₁S]
        omega
      obtain ⟨T, hT, hTcard, hTy⟩ := ihn (S.erase s₁) hcard' y hy'
      exact ⟨T, hT.trans (Finset.erase_subset s₁ S), hTcard, hTy⟩

private lemma exists_not_convexIndependent_subset_card {k : ℕ} {X : Finset (ℝ^k)}
    (hX : IsInGeneralPosition X) {Y : Finset (ℝ^k)} (hYX : Y ⊆ X)
    (hYnot : ¬ ConvexIndependent ℝ ((↑) : ↥(Y : Set (ℝ^k)) → ℝ^k)) :
    ∃ A ⊆ Y, A.card = k + 2 ∧ ¬ ConvexIndependent ℝ ((↑) : ↥(A : Set (ℝ^k)) → ℝ^k) := by
  rw [convexIndependent_coe_iff] at hYnot
  push_neg at hYnot
  obtain ⟨y, hyY, hyconv⟩ := hYnot
  obtain ⟨T, hTY, hTcard, hyT⟩ := caratheodory_finset (Y.erase y).card (Y.erase y) le_rfl y hyconv
  have hyTnot : y ∉ T := fun h => (Finset.ne_of_mem_erase (hTY h)) rfl
  let A := insert y T
  have hAY : A ⊆ Y := Finset.insert_subset_iff.mpr ⟨hyY, hTY.trans (Finset.erase_subset y Y)⟩
  have hTcard_eq : T.card = k + 1 := by
    by_contra hne
    have hAcard : A.card ≤ k + 1 := by
      simp [A, hyTnot]
      omega
    have hAaff : AffineIndependent ℝ ((↑) : ↥(A : Set (ℝ^k)) → ℝ^k) :=
      hX A (hAY.trans hYX) hAcard
    have hAconv := affineIndependent_implies_convexIndependent hAaff
    rw [convexIndependent_coe_iff] at hAconv
    have hAer : A.erase y = T := Finset.erase_insert hyTnot
    exact hAconv y (Finset.mem_insert_self y T) (hAer ▸ hyT)
  refine ⟨A, hAY, ?_, ?_⟩
  · simp [A, hyTnot, hTcard_eq]
  · rw [convexIndependent_coe_iff]
    push_neg
    refine ⟨y, Finset.mem_insert_self y T, ?_⟩
    rwa [Finset.erase_insert hyTnot]

private lemma exists_convexIndependent_subset_convexHull_eq {E : Type*} [DecidableEq E]
    [AddCommGroup E] [Module ℝ E] :
    ∀ n : ℕ, ∀ B : Finset E, B.card ≤ n →
      ∃ E' ⊆ B, ConvexIndependent ℝ ((↑) : ↥(E' : Set E) → E) ∧
        (B : Set E) ⊆ convexHull ℝ (E' : Set E) := by
  intro n
  induction n with
  | zero =>
    intro B hB
    have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hBe
    refine ⟨∅, Finset.Subset.rfl, ?_, by simp⟩
    rw [convexIndependent_coe_iff]
    intro x hx
    simp at hx
  | succ n ihn =>
    intro B hB
    by_cases hconv : ConvexIndependent ℝ ((↑) : ↥(B : Set E) → E)
    · exact ⟨B, Finset.Subset.rfl, hconv, subset_convexHull ℝ (B : Set E)⟩
    · rw [convexIndependent_coe_iff] at hconv
      push_neg at hconv
      obtain ⟨p, hpB, hpconv⟩ := hconv
      have hcard' : (B.erase p).card ≤ n := by
        rw [Finset.card_erase_of_mem hpB]
        omega
      obtain ⟨E', hE'B, hE'conv, hBE'⟩ := ihn (B.erase p) hcard'
      refine ⟨E', hE'B.trans (Finset.erase_subset p B), hE'conv, ?_⟩
      intro x hxB
      by_cases hxp : x = p
      · subst hxp
        exact convexHull_min hBE' (convex_convexHull ℝ (E' : Set E)) hpconv
      · exact hBE' (Finset.mem_erase.mpr ⟨hxp, hxB⟩)

private lemma lower_bound_card_of_subset_convexHull {k : ℕ} {B E' : Finset (ℝ^k)}
    (hBgp : IsInGeneralPosition B) (hBcard : B.card = k + 3)
    (hBE' : (B : Set (ℝ^k)) ⊆ convexHull ℝ (E' : Set (ℝ^k))) :
    k + 1 ≤ E'.card := by
  obtain ⟨S, hSB, hScard⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ B.card by omega)
  have hSaff : AffineIndependent ℝ ((↑) : ↥(S : Set (ℝ^k)) → ℝ^k) := hBgp S hSB (by omega)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s₀, hs₀⟩ := hSne
  have hE'ne : E'.Nonempty := by
    by_contra hE'e
    rw [Finset.not_nonempty_iff_eq_empty] at hE'e
    have hs₀mem := hBE' (hSB hs₀)
    rw [hE'e, Finset.coe_empty, convexHull_empty] at hs₀mem
    exact hs₀mem
  obtain ⟨e₀, he₀⟩ := hE'ne
  let gens : Finset (ℝ^k) := (E'.erase e₀).image (fun e => e - e₀)
  let V : Submodule ℝ (ℝ^k) := Submodule.span ℝ (gens : Set (ℝ^k))
  have hVrank : Module.finrank ℝ V ≤ E'.card - 1 := by
    have h1 : Module.finrank ℝ V ≤ gens.card := finrank_span_finset_le_card gens
    have h2 : gens.card ≤ (E'.erase e₀).card := Finset.card_image_le
    rw [Finset.card_erase_of_mem he₀] at h2
    omega
  have hsub_V : ∀ x ∈ B, x - e₀ ∈ V := by
    intro x hxB
    have hxconv := hBE' hxB
    rw [finset_mem_convexHull_iff] at hxconv
    obtain ⟨w, _, hw1, hw2⟩ := hxconv
    have hdiff : x - e₀ = ∑ e ∈ E'.erase e₀, w e • (e - e₀) := by
      have h1 : ∑ e ∈ E', w e • (e - e₀) = x - e₀ := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, hw2, one_smul]
      have hadd := Finset.add_sum_erase E' (fun e => w e • (e - e₀)) he₀
      simp only [sub_self, smul_zero, zero_add] at hadd
      rw [hadd, h1]
    rw [hdiff]
    apply Submodule.sum_mem
    intro e he
    apply Submodule.smul_mem
    apply Submodule.subset_span
    rw [Finset.mem_coe]
    exact Finset.mem_image_of_mem _ he
  have hS_V : ∀ s ∈ S, s -ᵥ s₀ ∈ V := by
    intro s hs
    have h1 := hsub_V s (hSB hs)
    have h2 := hsub_V s₀ (hSB hs₀)
    have heq : s -ᵥ s₀ = (s - e₀) - (s₀ - e₀) := by simp [vsub_eq_sub]
    rw [heq]
    exact V.sub_mem h1 h2
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ
    ((↑) : ↥(S : Set (ℝ^k)) → ℝ^k) ⟨s₀, hs₀⟩).mp hSaff
  let f : {x : ↥(S : Set (ℝ^k)) // x ≠ ⟨s₀, hs₀⟩} → V :=
    fun i => ⟨(i.1 : ℝ^k) -ᵥ s₀, hS_V i.1.1 i.1.2⟩
  have hlinV : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i, g i • ((i.1 : ℝ^k) -ᵥ s₀) = 0 := by
      have hval := congr_arg Subtype.val hg
      simpa [f] using hval
    exact (Fintype.linearIndependent_iff.mp hlin) g hg'
  have hcardV := hlinV.fintype_card_le_finrank
  rw [card_subtype_ne_coe S hs₀, hScard] at hcardV
  have hE'pos : 1 ≤ E'.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
  omega

private lemma generalPosition_k_add_three {k : ℕ} (hk : 2 ≤ k) (B : Finset (ℝ^k))
    (hBgp : IsInGeneralPosition B) (hBcard : B.card = k + 3) :
    ∃ Y ⊆ B, Y.card = k + 2 ∧ ConvexIndependent ℝ ((↑) : ↥(Y : Set (ℝ^k)) → ℝ^k) := by
  obtain ⟨E', hE'B, hE'conv, hBE'⟩ :=
    exists_convexIndependent_subset_convexHull_eq B.card B le_rfl
  have hE'lb := lower_bound_card_of_subset_convexHull hBgp hBcard hBE'
  have hE'ub : E'.card ≤ k + 3 := (Finset.card_le_card hE'B).trans hBcard.le
  rcases le_or_gt (k + 2) E'.card with hge | hlt
  · obtain ⟨Y, hYE', hYcard⟩ := Finset.exists_subset_card_eq hge
    exact ⟨Y, hYE'.trans hE'B, hYcard, convexIndependent_subset hYE' hE'conv⟩
  · have hE'card : E'.card = k + 1 := by omega
    have hsdiff_card : (B \ E').card = 2 := by
      rw [Finset.card_sdiff_of_subset hE'B, hBcard, hE'card]
      omega
    obtain ⟨x, y, hxy, hsdiff_eq⟩ := Finset.card_eq_two.mp hsdiff_card
    have hxmem_diff : x ∈ B \ E' := by rw [hsdiff_eq]; simp
    have hymem_diff : y ∈ B \ E' := by rw [hsdiff_eq]; simp
    have hxB : x ∈ B := (Finset.mem_sdiff.mp hxmem_diff).1
    have hxE' : x ∉ E' := (Finset.mem_sdiff.mp hxmem_diff).2
    have hyB : y ∈ B := (Finset.mem_sdiff.mp hymem_diff).1
    have hyE' : y ∉ E' := (Finset.mem_sdiff.mp hymem_diff).2
    have hxconv : x ∈ convexHull ℝ (E' : Set (ℝ^k)) := hBE' hxB
    have hyconv : y ∈ convexHull ℝ (E' : Set (ℝ^k)) := hBE' hyB
    rw [finset_mem_convexHull_iff] at hxconv hyconv
    obtain ⟨w₁, hw₁_nonneg, hw₁_sum, hw₁_pt⟩ := hxconv
    obtain ⟨w₂, hw₂_nonneg, hw₂_sum, hw₂_pt⟩ := hyconv
    have hw₁_pos : ∀ e ∈ E', 0 < w₁ e := by
      intro e heE'
      by_contra hle
      have hw₁e : w₁ e = 0 := le_antisymm (not_lt.mp hle) (hw₁_nonneg e heE')
      let S₁ := insert x (E'.erase e)
      have hx_er : x ∉ E'.erase e := fun h => hxE' (Finset.mem_of_mem_erase h)
      have hS₁B : S₁ ⊆ B := Finset.insert_subset_iff.mpr
        ⟨hxB, (Finset.erase_subset e E').trans hE'B⟩
      have hS₁card : S₁.card ≤ k + 1 := by
        simp [S₁, hx_er, Finset.card_erase_of_mem heE', hE'card]
      have hS₁aff := hBgp S₁ hS₁B hS₁card
      let u : ℝ^k → ℝ := fun z => if z = x then -1 else w₁ z
      have hu1 : ∑ z ∈ S₁, u z = 0 := by
        rw [Finset.sum_insert hx_er]
        have hux : u x = -1 := if_pos rfl
        have huer : ∑ z ∈ E'.erase e, u z = ∑ z ∈ E'.erase e, w₁ z :=
          Finset.sum_congr rfl fun z hz => if_neg (fun h : z = x => hx_er (h ▸ hz))
        have hadd := Finset.add_sum_erase E' w₁ heE'
        rw [hw₁e, zero_add] at hadd
        rw [hux, huer, hadd, hw₁_sum]
        ring
      have hu2 : ∑ z ∈ S₁, u z • z = 0 := by
        rw [Finset.sum_insert hx_er]
        have hux : u x • x = -x := by simp [u]
        have huer : ∑ z ∈ E'.erase e, u z • z = ∑ z ∈ E'.erase e, w₁ z • z :=
          Finset.sum_congr rfl fun z hz => by
            dsimp only [u]; rw [if_neg (fun h : z = x => hx_er (h ▸ hz))]
        have hadd := Finset.add_sum_erase E' (fun z => w₁ z • z) heE'
        rw [hw₁e, zero_smul, zero_add] at hadd
        rw [hux, huer, hadd, hw₁_pt]
        abel
      have h0 := affineIndependent_coe_sum_zero hS₁aff u hu1 hu2 x (Finset.mem_insert_self x _)
      simp [u] at h0
    have hw₂_pos : ∀ e ∈ E', 0 < w₂ e := by
      intro e heE'
      by_contra hle
      have hw₂e : w₂ e = 0 := le_antisymm (not_lt.mp hle) (hw₂_nonneg e heE')
      let S₁ := insert y (E'.erase e)
      have hy_er : y ∉ E'.erase e := fun h => hyE' (Finset.mem_of_mem_erase h)
      have hS₁B : S₁ ⊆ B := Finset.insert_subset_iff.mpr
        ⟨hyB, (Finset.erase_subset e E').trans hE'B⟩
      have hS₁card : S₁.card ≤ k + 1 := by
        simp [S₁, hy_er, Finset.card_erase_of_mem heE', hE'card]
      have hS₁aff := hBgp S₁ hS₁B hS₁card
      let u : ℝ^k → ℝ := fun z => if z = y then -1 else w₂ z
      have hu1 : ∑ z ∈ S₁, u z = 0 := by
        rw [Finset.sum_insert hy_er]
        have huy : u y = -1 := if_pos rfl
        have huer : ∑ z ∈ E'.erase e, u z = ∑ z ∈ E'.erase e, w₂ z :=
          Finset.sum_congr rfl fun z hz => if_neg (fun h : z = y => hy_er (h ▸ hz))
        have hadd := Finset.add_sum_erase E' w₂ heE'
        rw [hw₂e, zero_add] at hadd
        rw [huy, huer, hadd, hw₂_sum]
        ring
      have hu2 : ∑ z ∈ S₁, u z • z = 0 := by
        rw [Finset.sum_insert hy_er]
        have huy : u y • y = -y := by simp [u]
        have huer : ∑ z ∈ E'.erase e, u z • z = ∑ z ∈ E'.erase e, w₂ z • z :=
          Finset.sum_congr rfl fun z hz => by
            dsimp only [u]; rw [if_neg (fun h : z = y => hy_er (h ▸ hz))]
        have hadd := Finset.add_sum_erase E' (fun z => w₂ z • z) heE'
        rw [hw₂e, zero_smul, zero_add] at hadd
        rw [huy, huer, hadd, hw₂_pt]
        abel
      have h0 := affineIndependent_coe_sum_zero hS₁aff u hu1 hu2 y (Finset.mem_insert_self y _)
      simp [u] at h0
    let r : ℝ^k → ℝ := fun e => w₁ e / w₂ e
    have hr_inj : ∀ e₁ ∈ E', ∀ e₂ ∈ E', r e₁ = r e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hreq
      by_contra hne
      let t := r e₁
      have ht₁ : w₁ e₁ - t * w₂ e₁ = 0 := by
        simp only [t, r]
        rw [div_mul_cancel₀ _ (ne_of_gt (hw₂_pos e₁ he₁)), sub_self]
      have ht₂ : w₁ e₂ - t * w₂ e₂ = 0 := by
        have ht' : t = r e₂ := hreq
        simp only [ht', r]
        rw [div_mul_cancel₀ _ (ne_of_gt (hw₂_pos e₂ he₂)), sub_self]
      let E2 := (E'.erase e₁).erase e₂
      let S₂ := insert x (insert y E2)
      have hx_er : x ∉ insert y E2 := by
        rw [Finset.mem_insert]
        rintro (rfl | hxE2)
        · exact hxy rfl
        · exact hxE' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxE2))
      have hy_er : y ∉ E2 := fun h => hyE' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hS₂B : S₂ ⊆ B := Finset.insert_subset_iff.mpr ⟨hxB, Finset.insert_subset_iff.mpr
        ⟨hyB, ((Finset.erase_subset e₂ _).trans (Finset.erase_subset e₁ E')).trans hE'B⟩⟩
      have he₂' : e₂ ∈ E'.erase e₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, he₂⟩
      have hE2card : E2.card = k - 1 := by
        simp only [E2, Finset.card_erase_of_mem he₂', Finset.card_erase_of_mem he₁, hE'card]
        omega
      have hS₂card : S₂.card ≤ k + 1 := by
        simp only [S₂, Finset.card_insert_of_notMem hx_er, Finset.card_insert_of_notMem hy_er,
          hE2card]
        omega
      have hS₂aff := hBgp S₂ hS₂B hS₂card
      let u : ℝ^k → ℝ := fun z => if z = x then 1 else if z = y then -t else -(w₁ z - t * w₂ z)
      have hu_eq : ∀ z ∈ E2, u z = -(w₁ z - t * w₂ z) := by
        intro z hz
        have hzx : z ≠ x := fun h => hx_er (Finset.mem_insert_of_mem (h ▸ hz))
        have hzy : z ≠ y := fun h => hy_er (h ▸ hz)
        simp [u, hzx, hzy]
      have hu1 : ∑ z ∈ S₂, u z = 0 := by
        rw [Finset.sum_insert hx_er, Finset.sum_insert hy_er]
        have hux : u x = 1 := if_pos rfl
        have huy : u y = -t := by simp [u, Ne.symm hxy]
        have huer : ∑ z ∈ E2, u z = - ∑ z ∈ E2, (w₁ z - t * w₂ z) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl hu_eq
        have hadd2 := Finset.add_sum_erase (E'.erase e₁) (fun z => w₁ z - t * w₂ z) he₂'
        rw [ht₂, zero_add] at hadd2
        have hadd1 := Finset.add_sum_erase E' (fun z => w₁ z - t * w₂ z) he₁
        rw [ht₁, zero_add] at hadd1
        have hE'sum : ∑ z ∈ E2, (w₁ z - t * w₂ z) = 1 - t := by
          rw [show E2 = (E'.erase e₁).erase e₂ from rfl, hadd2, hadd1]
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hw₁_sum, hw₂_sum]
          ring
        rw [hux, huy, huer, hE'sum]
        ring
      have hu2 : ∑ z ∈ S₂, u z • z = 0 := by
        rw [Finset.sum_insert hx_er, Finset.sum_insert hy_er]
        have hux : u x • x = x := by simp [u]
        have huy : u y • y = -(t • y) := by simp [u, Ne.symm hxy]
        have huer : ∑ z ∈ E2, u z • z = - ∑ z ∈ E2, (w₁ z - t * w₂ z) • z := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro z hz
          rw [hu_eq z hz, neg_smul]
        have hadd2 := Finset.add_sum_erase (E'.erase e₁) (fun z => (w₁ z - t * w₂ z) • z) he₂'
        rw [ht₂, zero_smul, zero_add] at hadd2
        have hadd1 := Finset.add_sum_erase E' (fun z => (w₁ z - t * w₂ z) • z) he₁
        rw [ht₁, zero_smul, zero_add] at hadd1
        have hE'sum : ∑ z ∈ E2, (w₁ z - t * w₂ z) • z = x - t • y := by
          rw [show E2 = (E'.erase e₁).erase e₂ from rfl, hadd2, hadd1]
          simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hw₁_pt, hw₂_pt]
        rw [hux, huy, huer, hE'sum]
        abel
      have h0 := affineIndependent_coe_sum_zero hS₂aff u hu1 hu2 x (Finset.mem_insert_self x _)
      simp [u] at h0
    have hE'ne : E'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨emin, hemin, hrmin⟩ := Finset.exists_min_image E' r hE'ne
    obtain ⟨emax, hemax, hrmax⟩ := Finset.exists_max_image E' r hE'ne
    have hminmax : emin ≠ emax := by
      intro heq
      have hcard2 : 1 < E'.card := by omega
      obtain ⟨e', he', he'ne⟩ := Finset.exists_mem_ne hcard2 emin
      have h1 := hrmin e' he'
      have h2 := hrmax e' he'
      rw [← heq] at h2
      have hreq : r e' = r emin := le_antisymm h2 h1
      exact he'ne (hr_inj e' he' emin hemin hreq)
    have hemax' : emax ∈ E'.erase emin := Finset.mem_erase.mpr ⟨Ne.symm hminmax, hemax⟩
    have hrem_pos : 0 < ((E'.erase emin).erase emax).card := by
      rw [Finset.card_erase_of_mem hemax', Finset.card_erase_of_mem hemin, hE'card]
      omega
    obtain ⟨e₀, he₀rem⟩ := Finset.card_pos.mp hrem_pos
    have he₀_er : e₀ ∈ E'.erase emin := Finset.mem_of_mem_erase he₀rem
    have he₀ : e₀ ∈ E' := Finset.mem_of_mem_erase he₀_er
    have he₀_min : e₀ ≠ emin := Finset.ne_of_mem_erase he₀_er
    have he₀_max : e₀ ≠ emax := Finset.ne_of_mem_erase he₀rem
    have hr_lt1 : r emin < r e₀ :=
      lt_of_le_of_ne (hrmin e₀ he₀) (fun h => he₀_min.symm (hr_inj emin hemin e₀ he₀ h))
    have hr_lt2 : r e₀ < r emax :=
      lt_of_le_of_ne (hrmax e₀ he₀) (fun h => he₀_max (hr_inj e₀ he₀ emax hemax h))
    let Y := insert x (insert y (E'.erase e₀))
    have hxY_er : x ∉ insert y (E'.erase e₀) := by
      rw [Finset.mem_insert]
      rintro (rfl | hx')
      · exact hxy rfl
      · exact hxE' (Finset.mem_of_mem_erase hx')
    have hyY_er : y ∉ E'.erase e₀ := fun h => hyE' (Finset.mem_of_mem_erase h)
    have hYB : Y ⊆ B := Finset.insert_subset_iff.mpr ⟨hxB, Finset.insert_subset_iff.mpr
      ⟨hyB, (Finset.erase_subset e₀ E').trans hE'B⟩⟩
    have hYcard : Y.card = k + 2 := by
      simp only [Y, Finset.card_insert_of_notMem hxY_er, Finset.card_insert_of_notMem hyY_er,
        Finset.card_erase_of_mem he₀, hE'card]
      omega
    refine ⟨Y, hYB, hYcard, ?_⟩
    let t₀ := r e₀
    have ht₀pos : 0 < t₀ := div_pos (hw₁_pos e₀ he₀) (hw₂_pos e₀ he₀)
    have ht₀_eq : w₁ e₀ - t₀ * w₂ e₀ = 0 := by
      simp only [t₀, r]
      rw [div_mul_cancel₀ _ (ne_of_gt (hw₂_pos e₀ he₀)), sub_self]
    let α : ℝ^k → ℝ := fun z => if z = x then 1 else if z = y then -t₀ else -(w₁ z - t₀ * w₂ z)
    have hα_eq : ∀ z ∈ E'.erase e₀, α z = -(w₁ z - t₀ * w₂ z) := by
      intro z hz
      have hzx : z ≠ x := fun h => hxY_er (Finset.mem_insert_of_mem (h ▸ hz))
      have hzy : z ≠ y := fun h => hyY_er (h ▸ hz)
      simp [α, hzx, hzy]
    have hα1 : ∑ z ∈ Y, α z = 0 := by
      rw [Finset.sum_insert hxY_er, Finset.sum_insert hyY_er]
      have hαx : α x = 1 := if_pos rfl
      have hαy : α y = -t₀ := by simp [α, Ne.symm hxy]
      have hαer : ∑ z ∈ E'.erase e₀, α z = - ∑ z ∈ E'.erase e₀, (w₁ z - t₀ * w₂ z) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl hα_eq
      have hadd := Finset.add_sum_erase E' (fun z => w₁ z - t₀ * w₂ z) he₀
      rw [ht₀_eq, zero_add] at hadd
      have hE'sum : ∑ z ∈ E'.erase e₀, (w₁ z - t₀ * w₂ z) = 1 - t₀ := by
        rw [hadd]
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hw₁_sum, hw₂_sum]
        ring
      rw [hαx, hαy, hαer, hE'sum]
      ring
    have hα2 : ∑ z ∈ Y, α z • z = 0 := by
      rw [Finset.sum_insert hxY_er, Finset.sum_insert hyY_er]
      have hαx : α x • x = x := by simp [α]
      have hαy : α y • y = -(t₀ • y) := by simp [α, Ne.symm hxy]
      have hαer : ∑ z ∈ E'.erase e₀, α z • z = - ∑ z ∈ E'.erase e₀, (w₁ z - t₀ * w₂ z) • z := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro z hz
        rw [hα_eq z hz, neg_smul]
      have hadd := Finset.add_sum_erase E' (fun z => (w₁ z - t₀ * w₂ z) • z) he₀
      rw [ht₀_eq, zero_smul, zero_add] at hadd
      have hE'sum : ∑ z ∈ E'.erase e₀, (w₁ z - t₀ * w₂ z) • z = x - t₀ • y := by
        rw [hadd]
        simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hw₁_pt, hw₂_pt]
      rw [hαx, hαy, hαer, hE'sum]
      abel
    have hαx_pos : 0 < α x := by simp [α]
    have hαy_neg : α y < 0 := by simp [α, Ne.symm hxy, ht₀pos]
    have hemin_Y : emin ∈ Y :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he₀_min.symm, hemin⟩))
    have hemax_Y : emax ∈ Y :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he₀_max.symm, hemax⟩))
    have hαmin_pos : 0 < α emin := by
      rw [hα_eq emin (Finset.mem_erase.mpr ⟨he₀_min.symm, hemin⟩)]
      have hmul : r emin * w₂ emin < t₀ * w₂ emin :=
        mul_lt_mul_of_pos_right hr_lt1 (hw₂_pos emin hemin)
      have hdiv : r emin * w₂ emin = w₁ emin := div_mul_cancel₀ _ (ne_of_gt (hw₂_pos emin hemin))
      linarith
    have hαmax_neg : α emax < 0 := by
      rw [hα_eq emax (Finset.mem_erase.mpr ⟨he₀_max.symm, hemax⟩)]
      have hmul : t₀ * w₂ emax < r emax * w₂ emax :=
        mul_lt_mul_of_pos_right hr_lt2 (hw₂_pos emax hemax)
      have hdiv : r emax * w₂ emax = w₁ emax := div_mul_cancel₀ _ (ne_of_gt (hw₂_pos emax hemax))
      linarith
    rw [convexIndependent_coe_iff]
    intro q hqY hqconv
    rw [finset_mem_convexHull_iff] at hqconv
    obtain ⟨w, hw0, hw1, hw2⟩ := hqconv
    let β : ℝ^k → ℝ := fun z => if z = q then 1 else -w z
    have hβ1 : ∑ z ∈ Y, β z = 0 := by
      rw [← Finset.add_sum_erase Y β hqY]
      have hbq : β q = 1 := if_pos rfl
      have hber : ∑ z ∈ Y.erase q, β z = - ∑ z ∈ Y.erase q, w z := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun z hz => if_neg (Finset.ne_of_mem_erase hz)
      rw [hbq, hber, hw1]
      ring
    have hβ2 : ∑ z ∈ Y, β z • z = 0 := by
      rw [← Finset.add_sum_erase Y (fun z => β z • z) hqY]
      have hbq : β q • q = q := by simp [β]
      have hber : ∑ z ∈ Y.erase q, β z • z = - ∑ z ∈ Y.erase q, w z • z := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun z hz => by
          dsimp only [β]
          rw [if_neg (Finset.ne_of_mem_erase hz), neg_smul]
      rw [hbq, hber, hw2]
      abel
    let γ : ℝ^k → ℝ := fun z => α q * β z - β q * α z
    have hγq : γ q = 0 := by simp [γ]; ring
    have hγ1 : ∑ z ∈ Y.erase q, γ z = 0 := by
      have hadd := Finset.add_sum_erase Y γ hqY
      rw [hγq, zero_add] at hadd
      rw [hadd]
      simp only [γ, Finset.sum_sub_distrib, ← Finset.mul_sum, hβ1, hα1, mul_zero, sub_self]
    have hγ2 : ∑ z ∈ Y.erase q, γ z • z = 0 := by
      have hadd := Finset.add_sum_erase Y (fun z => γ z • z) hqY
      rw [hγq, zero_smul, zero_add] at hadd
      rw [hadd]
      have hsum : ∑ z ∈ Y, (α q * β z - β q * α z) • z =
          α q • ∑ z ∈ Y, β z • z - β q • ∑ z ∈ Y, α z • z := by
        simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, Finset.smul_sum]
      change ∑ z ∈ Y, (α q * β z - β q * α z) • z = 0
      rw [hsum, hβ2, hα2]
      simp
    have hYer_card : (Y.erase q).card ≤ k + 1 := by
      rw [Finset.card_erase_of_mem hqY, hYcard]
      omega
    have hYer_aff := hBgp (Y.erase q) ((Finset.erase_subset q Y).trans hYB) hYer_card
    have hγ0 := affineIndependent_coe_sum_zero hYer_aff γ hγ1 hγ2
    have hα_rel : ∀ z ∈ Y.erase q, α z = -(α q * w z) := by
      intro z hz
      have h := hγ0 z hz
      have hbq : β q = 1 := if_pos rfl
      have hbz : β z = -w z := if_neg (Finset.ne_of_mem_erase hz)
      simp only [γ, hbq, hbz, one_mul] at h
      linarith
    rcases lt_trichotomy (α q) 0 with hqneg | hqzero | hqpos
    · have hx_or : y ∈ Y.erase q ∨ emax ∈ Y.erase q := by
        by_cases hyq : y = q
        · right
          refine Finset.mem_erase.mpr ⟨fun h => ?_, hemax_Y⟩
          rw [← hyq] at h
          exact hyE' (h ▸ hemax)
        · exact Or.inl (Finset.mem_erase.mpr ⟨hyq, Finset.mem_insert_of_mem (Finset.mem_insert_self y _)⟩)
      rcases hx_or with hyer | hemaxer
      · have h1 := hα_rel y hyer
        have h2 : 0 ≤ -(α q * w y) := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hqneg) (hw0 y hyer))
        linarith
      · have h1 := hα_rel emax hemaxer
        have h2 : 0 ≤ -(α q * w emax) := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hqneg) (hw0 emax hemaxer))
        linarith
    · by_cases hxq : x = q
      · rw [hxq, hqzero] at hαx_pos
        exact lt_irrefl 0 hαx_pos
      · have hxer : x ∈ Y.erase q := Finset.mem_erase.mpr ⟨hxq, Finset.mem_insert_self x _⟩
        have h1 := hα_rel x hxer
        rw [hqzero, zero_mul, neg_zero] at h1
        linarith
    · have hx_or : x ∈ Y.erase q ∨ emin ∈ Y.erase q := by
        by_cases hxq : x = q
        · right
          refine Finset.mem_erase.mpr ⟨fun h => ?_, hemin_Y⟩
          rw [← hxq] at h
          exact hxE' (h ▸ hemin)
        · exact Or.inl (Finset.mem_erase.mpr ⟨hxq, Finset.mem_insert_self x _⟩)
      rcases hx_or with hxer | heminer
      · have h1 := hα_rel x hxer
        have h2 : -(α q * w x) ≤ 0 := neg_nonpos.mpr (mul_nonneg (le_of_lt hqpos) (hw0 x hxer))
        linarith
      · have h1 := hα_rel emin heminer
        have h2 : -(α q * w emin) ≤ 0 := neg_nonpos.mpr (mul_nonneg (le_of_lt hqpos) (hw0 emin heminer))
        linarith

private lemma nonempty_cardSet_aux {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : (cardSet k n).Nonempty := by
  rcases le_or_gt n (k + 1) with hn | hn
  · refine ⟨n, fun X hX hcard => ?_⟩
    obtain ⟨Y, hYX, hYcard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨Y, hYX, hYcard, ?_⟩
    exact affineIndependent_implies_convexIndependent (hX Y hYX (hYcard ▸ hn))
  · obtain ⟨N, hN⟩ := hypergraph_ramsey (α := ℝ^k) (k + 2) (k + 3) n
    refine ⟨N, fun X hX hcard => ?_⟩
    let P : Finset (ℝ^k) → Prop := fun S =>
      ¬ ConvexIndependent ℝ ((↑) : ↥(S : Set (ℝ^k)) → ℝ^k)
    rcases hN X hcard P with ⟨A, hAX, hAcard, hAP⟩ | ⟨B, hBX, hBcard, hBP⟩
    · exfalso
      have hAgp : IsInGeneralPosition A := fun Y hYA hYc => hX Y (hYA.trans hAX) hYc
      obtain ⟨Y, hYA, hYcard, hYconv⟩ := generalPosition_k_add_three hk A hAgp hAcard
      exact hAP Y hYA hYcard hYconv
    · refine ⟨B, hBX, hBcard, ?_⟩
      by_contra hBnot
      have hBgp : IsInGeneralPosition B := fun Y hYB hYc => hX Y (hYB.trans hBX) hYc
      obtain ⟨S, hSB, hScard, hSnot⟩ :=
        exists_not_convexIndependent_subset_card hBgp Finset.Subset.rfl hBnot
      exact hBP S hSB hScard hSnot



private noncomputable def stdBasis (m : ℕ) : Module.Basis (Fin m) ℝ (ℝ^m) :=
  (Module.finBasis ℝ (ℝ^m)).reindex (finCongr finrank_euclideanSpace_fin)

private noncomputable def dirVec (k : ℕ) (t : ℝ) : ℝ^(k + 1) :=
  ∑ j : Fin (k + 1), (t ^ (j : ℕ)) • stdBasis (k + 1) j

private noncomputable def projMap (k : ℕ) (t : ℝ) : ℝ^(k + 1) →ₗ[ℝ] ℝ^k :=
  (stdBasis (k + 1)).constr ℝ
    (Fin.cases (- ∑ i : Fin k, (t ^ (i.1 + 1)) • stdBasis k i) (fun i : Fin k => stdBasis k i))

private lemma projMap_dirVec {k : ℕ} (t : ℝ) : projMap k t (dirVec k t) = 0 := by
  simp only [projMap, dirVec, map_sum, map_smul, Module.Basis.constr_basis]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cases_zero, Fin.val_succ, Fin.cases_succ]
  rw [neg_add_cancel]

private lemma basis_sum_repr {n : ℕ} (e : Module.Basis (Fin n) ℝ (ℝ^n)) (x : ℝ^n) :
    ∑ j : Fin n, (e.repr x j) • e j = x := by
  apply e.repr.injective
  ext i
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finset_sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma ker_projMap_iff {k : ℕ} (t : ℝ) (x : ℝ^(k + 1)) :
    projMap k t x = 0 ↔ ∃ c : ℝ, x = c • dirVec k t := by
  constructor
  · intro hx
    let e := stdBasis (k + 1)
    let f := stdBasis k
    have hx_repr : x = ∑ j : Fin (k + 1), (e.repr x j) • e j := (basis_sum_repr e x).symm
    have hsum0 : ∑ i : Fin k, (e.repr x i.succ - e.repr x 0 * t ^ (i.1 + 1)) • f i = 0 := by
      have h1 : projMap k t x = ∑ j : Fin (k + 1), (e.repr x j) • projMap k t (e j) := by
        conv_lhs => rw [hx_repr]
        simp only [map_sum, map_smul]
      rw [hx] at h1
      have h2 : ∑ j : Fin (k + 1), (e.repr x j) • projMap k t (e j) =
          ∑ i : Fin k, (e.repr x i.succ - e.repr x 0 * t ^ (i.1 + 1)) • f i := by
        rw [Fin.sum_univ_succ]
        simp only [projMap, e, f]
        simp only [Module.Basis.constr_basis, Fin.cases_zero, Fin.cases_succ]
        rw [smul_neg, Finset.smul_sum]
        simp only [smul_smul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sub_smul]
        abel
      exact h2.symm.trans h1.symm
    have hcoeff := Fintype.linearIndependent_iff.mp f.linearIndependent _ hsum0
    refine ⟨e.repr x 0, ?_⟩
    conv_lhs => rw [hx_repr]
    rw [dirVec, Finset.smul_sum]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    congr 1
    · simp [e]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hi : e.repr x i.succ = e.repr x 0 * t ^ (i.1 + 1) := sub_eq_zero.mp (hcoeff i)
      simp only [hi, Fin.val_succ, smul_smul, e]
  · rintro ⟨c, rfl⟩
    rw [map_smul, projMap_dirVec, smul_zero]

private lemma poly_roots_finite : ∀ m : ℕ, ∀ c : Fin m → ℝ, (∃ j, c j ≠ 0) →
    ∃ S : Finset ℝ, ∀ t : ℝ, (∑ j : Fin m, c j * t ^ (j : ℕ)) = 0 → t ∈ S := by
  intro m
  induction m with
  | zero =>
    intro c ⟨j, _⟩
    exact Fin.elim0 j
  | succ m ihm =>
    intro c hc
    by_cases hlast : c (Fin.last m) = 0
    · have hc' : ∃ i : Fin m, c i.castSucc ≠ 0 := by
        obtain ⟨j, hj⟩ := hc
        by_cases hjm : j.1 = m
        · exfalso
          exact hj (by rwa [show j = Fin.last m from Fin.ext hjm])
        · have hjlt : j.1 < m := by omega
          exact ⟨⟨j.1, hjlt⟩, by simpa [Fin.castSucc] using hj⟩
      obtain ⟨S, hS⟩ := ihm (fun i => c i.castSucc) hc'
      refine ⟨S, fun t ht => ?_⟩
      rw [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero] at ht
      exact hS t ht
    · by_cases hroot : ∃ t₀ : ℝ, (∑ j : Fin (m + 1), c j * t₀ ^ (j : ℕ)) = 0
      · obtain ⟨t₀, ht₀⟩ := hroot
        cases m with
        | zero =>
          exfalso
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
            Fin.val_zero, pow_zero, mul_one] at ht₀
          exact hlast (by rw [show Fin.last 0 = (0 : Fin 1) from rfl]; exact ht₀)
        | succ m' =>
          let b : Fin (m' + 1) → ℝ := fun i =>
            ∑ j : Fin (m' + 2), if i.1 < j.1 then c j * t₀ ^ (j.1 - 1 - i.1) else 0
          have hblast : b (Fin.last m') ≠ 0 := by
            have hsingle : b (Fin.last m') = c (Fin.last (m' + 1)) := by
              dsimp only [b]
              rw [Finset.sum_eq_single (Fin.last (m' + 1))]
              · rw [if_pos (by simp [Fin.last])]
                simp [Fin.last]
              · intro j _ hj
                have hjle : j.1 ≤ m' + 1 := Nat.lt_succ_iff.mp j.2
                have hjne : j.1 ≠ m' + 1 := fun h => hj (Fin.ext h)
                have hnot : ¬ (Fin.last m').1 < j.1 := by simp [Fin.last]; omega
                rw [if_neg hnot]
              · intro h
                exact absurd (Finset.mem_univ _) h
            rw [hsingle]
            exact hlast
          obtain ⟨S, hS⟩ := ihm b ⟨Fin.last m', hblast⟩
          refine ⟨insert t₀ S, fun t ht => ?_⟩
          rw [Finset.mem_insert]
          by_cases heq : t = t₀
          · exact Or.inl heq
          · right
            apply hS t
            have hmul : (t - t₀) * (∑ i : Fin (m' + 1), b i * t ^ (i : ℕ)) =
                (∑ j : Fin (m' + 2), c j * t ^ (j : ℕ)) -
                (∑ j : Fin (m' + 2), c j * t₀ ^ (j : ℕ)) := by
              have h1 : (t - t₀) * (∑ i : Fin (m' + 1), b i * t ^ (i : ℕ)) =
                  ∑ i : Fin (m' + 1), ∑ j : Fin (m' + 2),
                    if i.1 < j.1 then c j * ((t - t₀) * (t₀ ^ (j.1 - 1 - i.1) * t ^ i.1)) else 0 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [b, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs <;> ring
              rw [h1, Finset.sum_comm, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hinner : (∑ i : Fin (m' + 1),
                  if i.1 < j.1 then c j * ((t - t₀) * (t₀ ^ (j.1 - 1 - i.1) * t ^ i.1)) else 0) =
                  c j * ∑ i ∈ Finset.range j.1,
                    (t₀ ^ (j.1 - (i + 1)) * t ^ (i + 1) - t₀ ^ (j.1 - i) * t ^ i) := by
                have h2 : (∑ i : Fin (m' + 1),
                    if i.1 < j.1 then c j * ((t - t₀) * (t₀ ^ (j.1 - 1 - i.1) * t ^ i.1)) else 0) =
                    c j * ∑ i : Fin (m' + 1),
                      if i.1 < j.1 then (t - t₀) * (t₀ ^ (j.1 - 1 - i.1) * t ^ i.1) else 0 := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  split_ifs <;> ring
                rw [h2]
                congr 1
                rw [Fin.sum_univ_eq_sum_range (fun i =>
                  if i < j.1 then (t - t₀) * (t₀ ^ (j.1 - 1 - i) * t ^ i) else 0) (m' + 1)]
                rw [← Finset.sum_filter]
                have hfilt : (Finset.range (m' + 1)).filter (fun i => i < j.1) = Finset.range j.1 := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_range]
                  have hjle : j.1 ≤ m' + 1 := Nat.lt_succ_iff.mp j.2
                  omega
                rw [hfilt]
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [Finset.mem_range] at hi
                have hpow : t₀ ^ (j.1 - i) = t₀ * t₀ ^ (j.1 - 1 - i) := by
                  have hexp : j.1 - i = (j.1 - 1 - i) + 1 := by omega
                  rw [hexp, pow_succ']
                have hpow2 : j.1 - (i + 1) = j.1 - 1 - i := by omega
                rw [hpow, hpow2, pow_succ]
                ring
              rw [hinner, Finset.sum_range_sub (fun i => t₀ ^ (j.1 - i) * t ^ i) j.1]
              simp only [Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, mul_one]
              ring
            rw [ht, ht₀, sub_self] at hmul
            exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr heq)
      · push_neg at hroot
        exact ⟨∅, fun t ht => absurd ht (hroot t)⟩

private lemma exists_dirVec_notMem_submodules {k : ℕ}
    (Ws : Finset (Submodule ℝ (ℝ^(k + 1)))) (hWs : ∀ W ∈ Ws, W < ⊤) :
    ∃ t : ℝ, ∀ W ∈ Ws, dirVec k t ∉ W := by
  let e := stdBasis (k + 1)
  have hfin : ∀ W ∈ Ws, ∃ S : Finset ℝ, ∀ t : ℝ, dirVec k t ∈ W → t ∈ S := by
    intro W hW
    obtain ⟨_, z, _, hzW⟩ := SetLike.lt_iff_le_and_exists.mp (hWs W hW)
    have hqz : W.mkQ z ≠ 0 := by
      intro h0
      exact hzW ((Submodule.Quotient.mk_eq_zero W).mp h0)
    let q := Module.finBasis ℝ (ℝ^(k + 1) ⧸ W)
    have hrep : q.repr (W.mkQ z) ≠ 0 := fun h =>
      hqz (by simpa using congr_arg q.repr.symm h)
    have hex : ∃ i, q.repr (W.mkQ z) i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hrep (Finsupp.ext hall)
    obtain ⟨i, hi⟩ := hex
    let φ : ℝ^(k + 1) →ₗ[ℝ] ℝ :=
      { toFun := fun v => q.repr (W.mkQ v) i
        map_add' := fun a b => by simp
        map_smul' := fun r a => by simp }
    have hφW : ∀ w ∈ W, φ w = 0 := fun w hw => by
      change q.repr (W.mkQ w) i = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero,
        Finsupp.zero_apply]
    have hφz : φ z ≠ 0 := hi
    have hc_ne : ∃ j : Fin (k + 1), φ (e j) ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hzr : z = ∑ j : Fin (k + 1), (e.repr z j) • e j := (basis_sum_repr e z).symm
      have hφz0 : φ z = 0 := by
        rw [hzr, map_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hall j, smul_zero]
      exact hφz hφz0
    obtain ⟨S, hS⟩ := poly_roots_finite (k + 1) (fun j => φ (e j)) hc_ne
    refine ⟨S, fun t ht => hS t ?_⟩
    have hsum_eq : (∑ j : Fin (k + 1), φ (e j) * t ^ (j : ℕ)) = φ (dirVec k t) := by
      dsimp only [dirVec, e]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hsum_eq]
    exact hφW _ ht
  let S : Finset ℝ := Ws.biUnion (fun W => if hW : W ∈ Ws then Classical.choose (hfin W hW) else ∅)
  have ht_ex : ∃ t : ℝ, t ∉ S := by
    by_cases hSne : S.Nonempty
    · refine ⟨S.max' hSne + 1, fun h => ?_⟩
      have hle := Finset.le_max' S (S.max' hSne + 1) h
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      exact ⟨0, by simp [hSne]⟩
  obtain ⟨t, htS⟩ := ht_ex
  refine ⟨t, fun W hW hmem => ?_⟩
  have hmem' : t ∈ Classical.choose (hfin W hW) := Classical.choose_spec (hfin W hW) t hmem
  exact htS (Finset.mem_biUnion.mpr ⟨W, hW, by simp [hW, hmem']⟩)

private noncomputable def spanDiff {k : ℕ} (Y : Finset (ℝ^(k + 1))) : Submodule ℝ (ℝ^(k + 1)) :=
  Submodule.span ℝ (((Y ×ˢ Y).image (fun p => p.1 - p.2) : Finset (ℝ^(k + 1))) : Set (ℝ^(k + 1)))

private lemma mem_spanDiff {k : ℕ} {Y : Finset (ℝ^(k + 1))} {y₁ y₂ : ℝ^(k + 1)}
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) : y₁ - y₂ ∈ spanDiff Y :=
  Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨(y₁, y₂), Finset.mem_product.mpr ⟨hy₁, hy₂⟩, rfl⟩))

private lemma spanDiff_lt_top {k : ℕ} {Y : Finset (ℝ^(k + 1))}
    (hYpos : 1 ≤ Y.card) (hYle : Y.card ≤ k + 1) :
    spanDiff Y < ⊤ := by
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
  let gens := (Y.erase y₀).image (fun y => y - y₀)
  let V := Submodule.span ℝ (gens : Set (ℝ^(k + 1)))
  have hsub : spanDiff Y ≤ V := by
    apply Submodule.span_le.mpr
    intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨⟨y₁, y₂⟩, hp, rfl⟩ := hz
    rw [Finset.mem_product] at hp
    have hmem : ∀ y ∈ Y, y - y₀ ∈ V := by
      intro y hy
      by_cases hy0 : y = y₀
      · subst hy0; simp
      · exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hy0, hy⟩)))
    have heq : y₁ - y₂ = (y₁ - y₀) - (y₂ - y₀) := by abel
    rw [heq]
    exact V.sub_mem (hmem y₁ hp.1) (hmem y₂ hp.2)
  have hVrank : Module.finrank ℝ V ≤ k := by
    have h1 : Module.finrank ℝ V ≤ gens.card := finrank_span_finset_le_card gens
    have h2 : gens.card ≤ (Y.erase y₀).card := Finset.card_image_le
    rw [Finset.card_erase_of_mem hy₀] at h2
    omega
  rw [lt_top_iff_ne_top]
  intro htop
  have hmemV : ∀ j : Fin (k + 1), stdBasis (k + 1) j ∈ V := fun j =>
    hsub (htop ▸ Submodule.mem_top)
  let g : Fin (k + 1) → V := fun j => ⟨stdBasis (k + 1) j, hmemV j⟩
  have hlinV : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ j : Fin (k + 1), c j • stdBasis (k + 1) j = 0 := by
      simpa [g] using congr_arg Subtype.val hc
    exact (Fintype.linearIndependent_iff.mp (stdBasis (k + 1)).linearIndependent) c hc'
  have hle := hlinV.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

private lemma cardSet_succ_subset {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    cardSet k n ⊆ cardSet (k + 1) n := by
  intro N hN X hXgp hXcard
  let Ys : Finset (Finset (ℝ^(k + 1))) :=
    X.powerset.filter (fun Y => 2 ≤ Y.card ∧ Y.card ≤ k + 1)
  let Ws : Finset (Submodule ℝ (ℝ^(k + 1))) := Ys.image spanDiff
  have hWs : ∀ W ∈ Ws, W < ⊤ := by
    intro W hW
    rw [Finset.mem_image] at hW
    obtain ⟨Y, hY, rfl⟩ := hW
    rw [Finset.mem_filter] at hY
    exact spanDiff_lt_top (show 1 ≤ Y.card by omega) hY.2.2
  obtain ⟨t, ht⟩ := exists_dirVec_notMem_submodules Ws hWs
  have havoid : ∀ Y ⊆ X, 2 ≤ Y.card → Y.card ≤ k + 1 → dirVec k t ∉ spanDiff Y := by
    intro Y hYX hY2 hYk
    apply ht (spanDiff Y)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYX, hY2, hYk⟩)
  let π := projMap k t
  have hπ_inj : Set.InjOn π (X : Set (ℝ^(k + 1))) := by
    intro x hx y hy hxy
    by_contra hne
    let Y : Finset (ℝ^(k + 1)) := {x, y}
    have hYX : Y ⊆ X := Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
    have hYcard : Y.card = 2 := Finset.card_pair hne
    have hnot := havoid Y hYX (by omega) (by omega)
    have hker : π (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨c, hc⟩ := (ker_projMap_iff t (x - y)).mp hker
    rcases eq_or_ne c 0 with rfl | hc0
    · simp only [zero_smul] at hc
      exact hne (sub_eq_zero.mp hc)
    · have hmem : dirVec k t ∈ spanDiff Y := by
        have heq : dirVec k t = c⁻¹ • (x - y) := by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [heq]
        exact Submodule.smul_mem _ _ (mem_spanDiff (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      exact hnot hmem
  let X' : Finset (ℝ^k) := X.image π
  have hX'card : N ≤ X'.card := by
    rw [Finset.card_image_of_injOn hπ_inj]
    exact hXcard
  have hX'gp : IsInGeneralPosition X' := by
    intro Z hZX' hZcard
    let Y : Finset (ℝ^(k + 1)) := X.filter (fun x => π x ∈ Z)
    have hYX : Y ⊆ X := Finset.filter_subset _ X
    have hYimg : Y.image π = Z := by
      ext z
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hxY, rfl⟩
        exact (Finset.mem_filter.mp hxY).2
      · intro hzZ
        obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp (hZX' hzZ)
        exact ⟨x, Finset.mem_filter.mpr ⟨hxX, hzZ⟩, rfl⟩
    have hYinj : Set.InjOn π (Y : Set (ℝ^(k + 1))) := hπ_inj.mono (Finset.coe_subset.mpr hYX)
    have hYcard : Y.card = Z.card := by
      rw [← hYimg, Finset.card_image_of_injOn hYinj]
    let eYZ : ↥(Y : Set (ℝ^(k + 1))) ≃ ↥(Z : Set (ℝ^k)) :=
      Equiv.ofBijective
        (fun y => ⟨π y.1, hYimg ▸ Finset.mem_image_of_mem π y.2⟩)
        ⟨fun y₁ y₂ h => Subtype.ext (hYinj y₁.2 y₂.2 (congr_arg Subtype.val h)),
         fun z => by
           have hz : z.1 ∈ Y.image π := hYimg.symm ▸ z.2
           obtain ⟨y, hyY, hyz⟩ := Finset.mem_image.mp hz
           exact ⟨⟨y, hyY⟩, Subtype.ext hyz⟩⟩
    refine (affineIndependent_equiv eYZ).mp ?_
    change AffineIndependent ℝ (fun y : ↥(Y : Set (ℝ^(k + 1))) => π y.1)
    rcases lt_or_ge Y.card 2 with hYsmall | hY2
    · haveI : Subsingleton ↥(Y : Set (ℝ^(k + 1))) := ⟨fun a b => by
        apply Subtype.ext
        by_contra hne
        have hsub : ({a.1, b.1} : Finset (ℝ^(k + 1))) ⊆ Y :=
          Finset.insert_subset_iff.mpr ⟨a.2, Finset.singleton_subset_iff.mpr b.2⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at hcard
        omega⟩
      exact affineIndependent_of_subsingleton ℝ _
    · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨y₀, hy₀⟩]
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum_ker : π (∑ i : {y : ↥(Y : Set (ℝ^(k + 1))) // y ≠ ⟨y₀, hy₀⟩},
          g i • (i.1.1 - y₀)) = 0 := by
        simp only [map_sum, map_smul, map_sub]
        simpa [vsub_eq_sub] using hg
      obtain ⟨c, hc⟩ := (ker_projMap_iff t _).mp hsum_ker
      have hnot := havoid Y hYX hY2 (hYcard ▸ hZcard)
      have hw_mem : (∑ i : {y : ↥(Y : Set (ℝ^(k + 1))) // y ≠ ⟨y₀, hy₀⟩},
          g i • (i.1.1 - y₀)) ∈ spanDiff Y := by
        apply Submodule.sum_mem
        intro i _
        exact Submodule.smul_mem _ _ (mem_spanDiff i.1.2 hy₀)
      have hc0 : c = 0 := by
        by_contra hne
        have hmem : dirVec k t ∈ spanDiff Y := by
          have heq : dirVec k t = c⁻¹ • ∑ i : {y : ↥(Y : Set (ℝ^(k + 1))) // y ≠ ⟨y₀, hy₀⟩},
              g i • (i.1.1 - y₀) := by
            rw [hc, smul_smul, inv_mul_cancel₀ hne, one_smul]
          rw [heq]
          exact Submodule.smul_mem _ _ hw_mem
        exact hnot hmem
      rw [hc0, zero_smul] at hc
      have hYaff := hXgp Y hYX (by omega)
      have hYlin := (affineIndependent_iff_linearIndependent_vsub ℝ
        ((↑) : ↥(Y : Set (ℝ^(k + 1))) → ℝ^(k + 1)) ⟨y₀, hy₀⟩).mp hYaff
      exact (Fintype.linearIndependent_iff.mp hYlin) g (by simpa [vsub_eq_sub] using hc)
  obtain ⟨Z, hZX', hZcard, hZconv⟩ := hN X' hX'gp hX'card
  let Y : Finset (ℝ^(k + 1)) := X.filter (fun x => π x ∈ Z)
  have hYX : Y ⊆ X := Finset.filter_subset _ X
  have hYimg : Y.image π = Z := by
    ext z
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hxY, rfl⟩
      exact (Finset.mem_filter.mp hxY).2
    · intro hzZ
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp (hZX' hzZ)
      exact ⟨x, Finset.mem_filter.mpr ⟨hxX, hzZ⟩, rfl⟩
  have hYinj : Set.InjOn π (Y : Set (ℝ^(k + 1))) := hπ_inj.mono (Finset.coe_subset.mpr hYX)
  have hYcard : Y.card = n := by
    rw [← hZcard, ← hYimg, Finset.card_image_of_injOn hYinj]
  refine ⟨Y, hYX, hYcard, ?_⟩
  rw [convexIndependent_coe_iff] at hZconv ⊢
  intro y hyY hyconv
  rw [finset_mem_convexHull_iff] at hyconv
  obtain ⟨w, hw0, hw1, hw2⟩ := hyconv
  have hmem_er : ∀ z ∈ Y.erase y, π z ∈ Z.erase (π y) := by
    intro z hz
    rw [Finset.mem_erase] at hz ⊢
    refine ⟨fun heq => hz.1 (hYinj hz.2 hyY heq), ?_⟩
    exact hYimg ▸ Finset.mem_image_of_mem π hz.2
  let w' : ℝ^k → ℝ := fun z' => ∑ z ∈ Y.erase y, if π z = z' then w z else 0
  have hw'0 : ∀ z' ∈ Z.erase (π y), 0 ≤ w' z' := by
    intro z' _
    apply Finset.sum_nonneg
    intro z hz
    split_ifs
    · exact hw0 z hz
    · exact le_rfl
  have hw'1 : ∑ z' ∈ Z.erase (π y), w' z' = 1 := by
    dsimp only [w']
    rw [Finset.sum_comm]
    have hstep : ∀ z ∈ Y.erase y, (∑ z' ∈ Z.erase (π y), if π z = z' then w z else 0) = w z := by
      intro z hz
      rw [Finset.sum_eq_single (π z)]
      · rw [if_pos rfl]
      · intro z' _ hne
        rw [if_neg (Ne.symm hne)]
      · intro hnot
        exact absurd (hmem_er z hz) hnot
    rw [Finset.sum_congr rfl hstep, hw1]
  have hw'2 : ∑ z' ∈ Z.erase (π y), w' z' • z' = π y := by
    dsimp only [w']
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    have hstep : ∀ z ∈ Y.erase y,
        (∑ z' ∈ Z.erase (π y), (if π z = z' then w z else 0) • z') = w z • π z := by
      intro z hz
      rw [Finset.sum_eq_single (π z)]
      · rw [if_pos rfl]
      · intro z' _ hne
        rw [if_neg (Ne.symm hne), zero_smul]
      · intro hnot
        exact absurd (hmem_er z hz) hnot
    rw [Finset.sum_congr rfl hstep]
    have hπsum : ∑ z ∈ Y.erase y, w z • π z = π (∑ z ∈ Y.erase y, w z • z) := by
      simp only [map_sum, map_smul]
    rw [hπsum, hw2]
  have hZmem : π y ∈ Z := hYimg ▸ Finset.mem_image_of_mem π hyY
  exact hZconv (π y) hZmem (finset_mem_convexHull_iff.mpr ⟨w', hw'0, hw'1, hw'2⟩)

theorem solution : type_of% @Erdos651.erdos_651.variants.antitone := by
  intro k hk n
  have hne : (cardSet k n).Nonempty := nonempty_cardSet_aux hk n
  exact f_le (cardSet_succ_subset hk n (Nat.sInf_mem hne))

end Submission
