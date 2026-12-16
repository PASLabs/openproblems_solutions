import FormalConjectures.OEIS.«105751»
namespace Submission
def t (j : ℕ) : GaussianInt := ⟨1, (j : ℤ) + 1⟩
def G (n : ℕ) : GaussianInt := ∏ j ∈ Finset.range n, t j
theorem a_eq (n : ℕ) : OeisA105751.a n = (G n).im := by
  have h : (∏ k ∈ Finset.range (n + 1), ((1 : ℂ) + (k : ℂ) * Complex.I))
      = GaussianInt.toComplex (G n) := by
    rw [Finset.prod_range_succ', G, map_prod]
    simp only [Nat.cast_zero, zero_mul, add_zero, mul_one]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [GaussianInt.toComplex_def]
    simp [t]
  show Int.floor ((∏ k ∈ Finset.range (n + 1), ((1 : ℂ) + (k : ℂ) * Complex.I)).im) = _
  rw [h, ← GaussianInt.intCast_im, Int.floor_intCast]
theorem G_succ (n : ℕ) : G (n + 1) = G n * t n := Finset.prod_range_succ _ _
theorem re_succ (n : ℕ) : (G (n + 1)).re = (G n).re - (n + 1) * (G n).im := by
  rw [G_succ, Zsqrtd.re_mul]; simp only [t]; ring
theorem im_succ (n : ℕ) : (G (n + 1)).im = (G n).im + (n + 1) * (G n).re := by
  rw [G_succ, Zsqrtd.im_mul]; simp only [t]; ring
theorem mod3 (m : ℕ) : (((G (3 * m)).re : ℤ) : ZMod 3) ≠ 0 ∧ (((G (3 * m)).im : ℤ) : ZMod 3) = 0 := by
  have t3 : (3 : ZMod 3) = 0 := by decide
  induction m with
  | zero => constructor <;> decide
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by ring
    have hr : (((G (3 * (m + 1))).re : ℤ) : ZMod 3) = -((G (3 * m)).re : ℤ) := by
      rw [e, re_succ, re_succ, im_succ, re_succ, im_succ]
      push_cast; rw [h2, t3]; ring_nf; reduce_mod_char
    have hi : (((G (3 * (m + 1))).im : ℤ) : ZMod 3) = 0 := by
      rw [e, im_succ, re_succ, im_succ, re_succ, im_succ]
      push_cast; rw [h2, t3]; ring_nf
    exact ⟨by rw [hr]; exact neg_ne_zero.2 h1, hi⟩
theorem ne_zero (m : ℕ) : OeisA105751.a (3 * m + 1) ≠ 0 := by
  rw [a_eq]
  intro h
  have h3 := congrArg (fun z : ℤ => (z : ZMod 3)) h
  have t3 : (3 : ZMod 3) = 0 := by decide
  simp only [im_succ] at h3
  push_cast at h3
  rw [(mod3 m).2, t3] at h3
  apply (mod3 m).1
  linear_combination h3
abbrev qm (p : ℕ) := Ideal.Quotient.mk (Ideal.span {(p : GaussianInt)})
theorem qm_eq {p : ℕ} {x y : GaussianInt} (c : GaussianInt) (h : x - y = p * c) : qm p x = qm p y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact ⟨c, h⟩
theorem star_small {p : ℕ} : qm p (star (G (p - 1))) = qm p (G (p - 1)) := by
  unfold G
  rw [star_prod, map_prod, map_prod, ← Finset.prod_range_reflect (fun j => qm p (t j))]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  refine qm_eq ⟨0, -1⟩ ?_
  have hc : ((p - 1 - 1 - j : ℕ) : ℤ) = p - 1 - 1 - j := by omega
  rw [Zsqrtd.ext_iff]
  simp only [t, Zsqrtd.star_mk, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_natCast, Zsqrtd.im_natCast, hc]
  constructor <;> ring
theorem G_p {p : ℕ} (hp : 0 < p) : qm p (G p) = qm p (G (p - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel, G_succ]
  refine qm_eq (G k * ⟨0, 1⟩) ?_
  have : t k - 1 = ((k + 1 : ℕ) : GaussianInt) * ⟨0, 1⟩ := by
    rw [Zsqrtd.ext_iff]
    simp only [t, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one,
      Zsqrtd.im_one, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    constructor <;> push_cast <;> ring
  linear_combination G k * this
theorem star_p {p : ℕ} (hp : 0 < p) : qm p (star (G p)) = qm p (G p) := by
  rw [G_p hp, ← star_small]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (G_p hp))
  refine qm_eq (star c) ?_
  rw [← star_sub, hc, star_mul, star_natCast, mul_comm]
theorem G_2p (p : ℕ) : qm p (G (2 * p)) = qm p (G p * G p) := by
  have : G (2 * p) = G p * ∏ j ∈ Finset.range p, t (p + j) := by
    rw [two_mul, G, Finset.prod_range_add]; rfl
  rw [this, map_mul, map_mul]
  congr 1
  unfold G
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  refine qm_eq ⟨0, 1⟩ ?_
  rw [Zsqrtd.ext_iff]
  simp only [t, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul,
    Zsqrtd.re_natCast, Zsqrtd.im_natCast]
  constructor <;> push_cast <;> ring
theorem star_2p {p : ℕ} (hp : 0 < p) : qm p (star (G (2 * p))) = qm p (G (2 * p)) := by
  have h1 : qm p (star (G (2 * p))) = qm p (star (G p * G p)) := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (G_2p p))
    refine qm_eq (star c) ?_
    rw [← star_sub, hc, star_mul, star_natCast, mul_comm]
  rw [h1, G_2p, star_mul, map_mul, map_mul, star_p hp]
theorem dvd_im {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {z : GaussianInt}
    (h : qm p (star z) = qm p z) : (p : ℤ) ∣ z.im := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
  have h3 := congrArg Zsqrtd.im hc
  simp only [Zsqrtd.im_sub, Zsqrtd.im_star, Zsqrtd.im_mul, Zsqrtd.re_natCast,
    Zsqrtd.im_natCast] at h3
  have h4 : (p : ℤ) ∣ 2 * z.im := ⟨-c.im, by linear_combination -h3⟩
  rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h4 with h5 | h5
  · have h6 : p ∣ 2 := by exact_mod_cast h5
    exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h6) h2
  · exact h5
theorem solution : type_of% @OeisA105751.prime_divides_some_term := by
  intro p hp
  by_cases h2 : p = 2
  · subst h2; refine ⟨4, ?_⟩; rw [a_eq]; decide +kernel
  by_cases h3 : p = 3
  · subst h3; refine ⟨2, ?_⟩; rw [a_eq]; decide +kernel
  have h30 : p % 3 ≠ 0 := by
    intro h
    exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)).symm
  have : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h | h
  · refine ⟨p, ?_, ?_⟩
    · have e : p = 3 * (p / 3) + 1 := by omega
      rw [e]; exact ne_zero _
    · rw [a_eq]; exact dvd_im hp h2 (star_p hp.pos)
  · refine ⟨2 * p, ?_, ?_⟩
    · have e : 2 * p = 3 * (2 * p / 3) + 1 := by omega
      rw [e]; exact ne_zero _
    · rw [a_eq]; exact dvd_im hp h2 (star_2p hp.pos)
end Submission
