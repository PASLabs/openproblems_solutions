import FormalConjectures.Arxiv.«2605.12342».Conjecture1
namespace Submission
open Equiv Equiv.Perm Arxiv.«2605.12342» Fin.CommRing

abbrev Pm := Equiv.Perm (Fin 4)
abbrev Pt := Equiv.Perm (Fin 3)

/-- Every permutation of `Fin 3` is affine: `x ↦ par s * x + s 0`. -/
abbrev par (s : Pt) : Fin 3 := s 1 - s 0

lemma app_mul : ∀ s t : Pt, (s * t) 0 = par s * t 0 + s 0 := by decide
lemma app_inv : ∀ s : Pt, s⁻¹ 0 = -(par s * s 0) := by decide
lemma par_sign : ∀ s : Pt, par s = if sign s = 1 then 1 else 2 := by decide

/-- Label of the perfect matching of `Fin 4` containing the pair `i j`. -/
abbrev mt : Fin 4 → Fin 4 → Fin 3 :=
  ![![0, 0, 1, 2], ![0, 0, 2, 1], ![1, 2, 0, 0], ![2, 1, 0, 0]]

/-- Affine coordinates of the image of `s` in `S3` acting on matchings. -/
abbrev rr (s : Pm) : Fin 3 := mt (s 0) (s 1)
abbrev pp (s : Pm) : Fin 3 := mt (s 0) (s 2) - mt (s 0) (s 1)

lemma pp_mul : ∀ s t : Pm, pp (s * t) = pp s * pp t := by decide +kernel
lemma rr_mul : ∀ s t : Pm, rr (s * t) = pp s * rr t + rr s := by decide +kernel
lemma pp_inv : ∀ s : Pm, pp s⁻¹ = pp s := by decide +kernel
lemma rr_inv : ∀ s : Pm, rr s⁻¹ = -(pp s * rr s) := by decide +kernel
lemma pp_sq : ∀ s : Pm, pp s * pp s = 1 := by decide +kernel
lemma pp_sign : ∀ s : Pm, pp s = if sign s = 1 then 1 else 2 := by decide +kernel

lemma par_eq (s : Pm) (t : Pt) (h : sign s = sign t) : pp s = par t := by
  rw [pp_sign, par_sign, h]

lemma mem_gamma {m n : ℕ} (g : Perm (Fin m) × Perm (Fin n)) :
    g ∈ gammaSubgroup m n ↔ sign g.1 = sign g.2 := by
  simp only [gammaSubgroup, signDiffHom, MonoidHom.mem_ker, MonoidHom.mul_apply,
    MonoidHom.inv_apply, MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
    mul_inv_eq_one]

abbrev Pr (l1 l2 b : Fin 3) (g : Pm × Pt) : Prop :=
  l1 * rr g.1 + l2 * g.2 0 = b * (1 - pp g.1)

lemma one_pr : ∀ l1 l2 b : Fin 3, Pr l1 l2 b 1 := by decide +kernel

def H (l1 l2 b : Fin 3) : Subgroup (gammaSubgroup 4 3) where
  carrier := {g | Pr l1 l2 b g.1}
  mul_mem' := by
    rintro ⟨⟨s, t⟩, hg⟩ ⟨⟨u, v⟩, hh⟩ h1 h2
    have pt : par t = pp s := (par_eq s t ((mem_gamma _).1 hg)).symm
    simp only [Set.mem_setOf_eq, Pr] at h1 h2
    show l1 * rr (s * u) + l2 * (t * v) 0 = b * (1 - pp (s * u))
    rw [rr_mul, app_mul, pp_mul, pt]
    linear_combination pp s * h2 + h1
  one_mem' := one_pr l1 l2 b
  inv_mem' := by
    rintro ⟨⟨s, t⟩, hg⟩ h1
    have pt : par t = pp s := (par_eq s t ((mem_gamma _).1 hg)).symm
    simp only [Set.mem_setOf_eq, Pr] at h1
    show l1 * rr s⁻¹ + l2 * t⁻¹ 0 = b * (1 - pp s⁻¹)
    rw [rr_inv, app_inv, pp_inv, pt]
    linear_combination (-pp s) * h1 + b * pp_sq s

lemma mem_H (l1 l2 b : Fin 3) (g : gammaSubgroup 4 3) : g ∈ H l1 l2 b ↔ Pr l1 l2 b g.1 :=
  Iff.rfl

lemma key : ∀ a1 a2 p c1 c2 q : Fin 3, ∃ l1 l2 b : Fin 3,
    l1 * a1 + l2 * a2 = b * (1 - p) ∧ l1 * c1 + l2 * c2 = b * (1 - q) ∧
    (l1 ≠ 0 ∨ l2 ≠ 0 ∨ b ≠ 0) := by decide +kernel

abbrev cyc : Pm := Equiv.swap 1 2 * Equiv.swap 2 3
abbrev cyc3 : Pt := Equiv.swap 0 1 * Equiv.swap 1 2
abbrev z1 : Pm × Pt := (cyc, 1)
abbrev z2 : Pm × Pt := (1, cyc3)
abbrev z3 : Pm × Pt := (Equiv.swap 2 3, Equiv.swap 1 2)

lemma z1m : z1 ∈ gammaSubgroup 4 3 := (mem_gamma _).2 (by decide +kernel)
lemma z2m : z2 ∈ gammaSubgroup 4 3 := (mem_gamma _).2 (by decide +kernel)
lemma z3m : z3 ∈ gammaSubgroup 4 3 := (mem_gamma _).2 (by decide +kernel)

lemma wit : ∀ l1 l2 b : Fin 3, (l1 ≠ 0 ∨ l2 ≠ 0 ∨ b ≠ 0) →
    ¬ Pr l1 l2 b z1 ∨ ¬ Pr l1 l2 b z2 ∨ ¬ Pr l1 l2 b z3 := by decide +kernel

theorem solution : type_of% @Arxiv.«2605.12342».conjecture_1.variants.rank_4_3 := by
  intro h1 h2 htop
  obtain ⟨l1, l2, b, e1, e2, hne⟩ :=
    key (rr h1.1.1) (h1.1.2 0) (pp h1.1.1) (rr h2.1.1) (h2.1.2 0) (pp h2.1.1)
  have hle : Subgroup.closure {h1, h2} ≤ H l1 l2 b := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact e1
    · exact e2
  rw [htop] at hle
  rcases wit l1 l2 b hne with h | h | h
  · exact h ((mem_H l1 l2 b ⟨z1, z1m⟩).1 (hle (Subgroup.mem_top _)))
  · exact h ((mem_H l1 l2 b ⟨z2, z2m⟩).1 (hle (Subgroup.mem_top _)))
  · exact h ((mem_H l1 l2 b ⟨z3, z3m⟩).1 (hle (Subgroup.mem_top _)))

end Submission
