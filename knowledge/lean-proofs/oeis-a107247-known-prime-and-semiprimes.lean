import FormalConjectures.OEIS.«107247»
namespace Submission
open OeisA107247

lemma semi {n p q : ℕ} (h : n = p * q) (hp : p.Prime) (hq : q.Prime) : n.IsSemiprime := by
  rw [h]; exact Nat.Prime.mul_isAlmostPrime_two hp hq

set_option maxRecDepth 4000 in
theorem solution : type_of% @OeisA107247.known_prime_and_semiprimes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show a 8 = 2 by simp [a, Finset.sum_range_succ, nonacci]]; norm_num
  · exact semi (p := 2) (q := 3) (by simp [a, Finset.sum_range_succ, nonacci]) (by norm_num) (by norm_num)
  · exact semi (p := 2) (q := 11) (by simp [a, Finset.sum_range_succ, nonacci]) (by norm_num) (by norm_num)
  · exact semi (p := 2) (q := 43) (by simp [a, Finset.sum_range_succ, nonacci]) (by norm_num) (by norm_num)
  · exact semi (p := 2) (q := 683) (by simp [a, Finset.sum_range_succ, nonacci]) (by norm_num) (by norm_num)
  · exact semi (p := 2) (q := 2731) (by simp [a, Finset.sum_range_succ, nonacci]) (by norm_num) (by norm_num)
  · exact semi (p := 2) (q := 43691) (by simp [a, Finset.sum_range_succ, nonacci]) (by norm_num) (by norm_num)
  · exact semi (p := 37) (q := 9419) (by simp [a, Finset.sum_range_succ, nonacci]) (by norm_num) (by norm_num)
  · exact semi (p := 71) (q := 5045088967) (by simp [a, Finset.sum_range_succ, nonacci]) (by norm_num) (by norm_num)
end Submission
