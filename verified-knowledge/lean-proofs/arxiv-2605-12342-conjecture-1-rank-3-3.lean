import FormalConjectures.Arxiv.«2605.12342».Conjecture1
namespace Submission
open Equiv Equiv.Perm Arxiv.«2605.12342» Fin.CommRing

abbrev Pm := Equiv.Perm (Fin 3)

/-- Every permutation of `Fin 3` is affine: `x ↦ par s * x + s 0`. -/
abbrev par (s : Pm) : Fin 3 := s 1 - s 0

lemma par_mul : ∀ s t : Pm, par (s * t) = par s * par t := by decide
lemma app_mul : ∀ s t : Pm, (s * t) 0 = par s * t 0 + s 0 := by decide
lemma par_inv : ∀ s : Pm, par s⁻¹ = par s := by decide
lemma app_inv : ∀ s : Pm, s⁻¹ 0 = -(par s * s 0) := by decide
lemma par_sq : ∀ s : Pm, par s * par s = 1 := by decide
lemma par_eq : ∀ s t : Pm, sign s = sign t → par s = par t := by decide

lemma mem_gamma {m n : ℕ} (g : Perm (Fin m) × Perm (Fin n)) :
    g ∈ gammaSubgroup m n ↔ sign g.1 = sign g.2 := by
  simp only [gammaSubgroup, signDiffHom, MonoidHom.mem_ker, MonoidHom.mul_apply,
    MonoidHom.inv_apply, MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
    mul_inv_eq_one]

abbrev Pr (l1 l2 b : Fin 3) (g : Pm × Pm) : Prop :=
  l1 * g.1 0 + l2 * g.2 0 = b * (1 - par g.1)

lemma one_pr : ∀ l1 l2 b : Fin 3, Pr l1 l2 b 1 := by decide

def H (l1 l2 b : Fin 3) : Subgroup (gammaSubgroup 3 3) where
  carrier := {g | Pr l1 l2 b g.1}
  mul_mem' := by
    rintro ⟨⟨s, t⟩, hg⟩ ⟨⟨u, v⟩, hh⟩ h1 h2
    have pt : par t = par s := (par_eq s t ((mem_gamma _).1 hg)).symm
    have pv : par v = par u := (par_eq u v ((mem_gamma _).1 hh)).symm
    simp only [Set.mem_setOf_eq, Pr] at h1 h2
    show l1 * (s * u) 0 + l2 * (t * v) 0 = b * (1 - par (s * u))
    rw [app_mul, app_mul, par_mul, pt]
    linear_combination par s * h2 + h1
  one_mem' := one_pr l1 l2 b
  inv_mem' := by
    rintro ⟨⟨s, t⟩, hg⟩ h1
    have pt : par t = par s := (par_eq s t ((mem_gamma _).1 hg)).symm
    simp only [Set.mem_setOf_eq, Pr] at h1
    show l1 * s⁻¹ 0 + l2 * t⁻¹ 0 = b * (1 - par s⁻¹)
    rw [app_inv, app_inv, par_inv, pt]
    linear_combination (-par s) * h1 + b * par_sq s

lemma key : ∀ a1 a2 p c1 c2 q : Fin 3, ∃ l1 l2 b : Fin 3,
    l1 * a1 + l2 * a2 = b * (1 - p) ∧ l1 * c1 + l2 * c2 = b * (1 - q) ∧
    (l1 ≠ 0 ∨ l2 ≠ 0 ∨ b ≠ 0) := by decide +kernel

abbrev cyc : Pm := Equiv.swap 0 1 * Equiv.swap 1 2
abbrev z1 : Pm × Pm := (cyc, 1)
abbrev z2 : Pm × Pm := (1, cyc)
abbrev z3 : Pm × Pm := (Equiv.swap 1 2, Equiv.swap 1 2)

lemma z1m : z1 ∈ gammaSubgroup 3 3 := (mem_gamma _).2 (by decide)
lemma z2m : z2 ∈ gammaSubgroup 3 3 := (mem_gamma _).2 (by decide)
lemma z3m : z3 ∈ gammaSubgroup 3 3 := (mem_gamma _).2 rfl

lemma wit : ∀ l1 l2 b : Fin 3, (l1 ≠ 0 ∨ l2 ≠ 0 ∨ b ≠ 0) →
    ¬ Pr l1 l2 b z1 ∨ ¬ Pr l1 l2 b z2 ∨ ¬ Pr l1 l2 b z3 := by decide

theorem solution : type_of% @Arxiv.«2605.12342».conjecture_1.variants.rank_3_3 := by
  intro h1 h2 htop
  obtain ⟨l1, l2, b, e1, e2, hne⟩ :=
    key (h1.1.1 0) (h1.1.2 0) (par h1.1.1) (h2.1.1 0) (h2.1.2 0) (par h2.1.1)
  have hle : Subgroup.closure {h1, h2} ≤ H l1 l2 b := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact e1
    · exact e2
  rw [htop] at hle
  rcases wit l1 l2 b hne with h | h | h
  · exact h (hle (Subgroup.mem_top ⟨z1, z1m⟩))
  · exact h (hle (Subgroup.mem_top ⟨z2, z2m⟩))
  · exact h (hle (Subgroup.mem_top ⟨z3, z3m⟩))

end Submission
