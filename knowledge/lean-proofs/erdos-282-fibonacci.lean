import FormalConjectures.ErdosProblems.«282»
namespace Submission
open Filter

lemma rem_nonpos (A : Set ℕ) {x : ℚ} (hx : x ≤ 0) (t : ℕ) :
    Erdos282.greedyUnitFractionRem A x t = 0 := by
  rw [Erdos282.greedyUnitFractionRem, if_pos hx]

lemma rem_zero (A : Set ℕ) {x : ℚ} (hx : 0 < x) :
    Erdos282.greedyUnitFractionRem A x 0 =
      x - 1 / ((sInf {n : ℕ | n ∈ A ∧ 1 / x ≤ n} : ℕ) : ℚ) := by
  rw [Erdos282.greedyUnitFractionRem, if_neg (not_le.2 hx)]

lemma rem_succ (A : Set ℕ) {x : ℚ} (hx : 0 < x) (t : ℕ) :
    Erdos282.greedyUnitFractionRem A x (t + 1) =
      Erdos282.greedyUnitFractionRem (A \ {sInf {n : ℕ | n ∈ A ∧ 1 / x ≤ n}})
        (x - 1 / ((sInf {n : ℕ | n ∈ A ∧ 1 / x ≤ n} : ℕ) : ℚ)) t := by
  rw [Erdos282.greedyUnitFractionRem, if_neg (not_le.2 hx)]

lemma key : ∀ p : ℕ, ∀ (A : Set ℕ) (x : ℚ), x.num.toNat ≤ p → 0 < x → x ≤ 1 →
    (∀ k : ℕ, 1 / x ≤ k → k ∈ A) →
    ∃ T, ∀ t ≥ T, Erdos282.greedyUnitFractionRem A x t = 0 := by
  intro p
  induction p with
  | zero =>
    intro A x hp hx _ _
    have := Rat.num_pos.2 hx
    omega
  | succ p ih =>
    intro A x hp hx hx1 hA
    have hne : ⌈1 / x⌉₊ ∈ {n : ℕ | n ∈ A ∧ 1 / x ≤ n} := ⟨hA _ (Nat.le_ceil _), Nat.le_ceil _⟩
    have hn1 : 1 / x ≤ ((sInf {n : ℕ | n ∈ A ∧ 1 / x ≤ n} : ℕ) : ℚ) := (Nat.sInf_mem ⟨_, hne⟩).2
    have hn2 : sInf {n : ℕ | n ∈ A ∧ 1 / x ≤ n} ≤ ⌈1 / x⌉₊ := Nat.sInf_le hne
    have hrs := rem_succ A hx
    have hr0 := rem_zero A hx
    generalize sInf {n : ℕ | n ∈ A ∧ 1 / x ≤ n} = n at hn1 hn2 hrs hr0
    have hn3 : (n : ℚ) < 1 / x + 1 :=
      lt_of_le_of_lt (Nat.cast_le.2 hn2) (Nat.ceil_lt_add_one (by positivity))
    have hnpos : (0 : ℚ) < n := lt_of_lt_of_le (by positivity) hn1
    have h1 : (n : ℚ) * x < 1 + x := by
      have := mul_lt_mul_of_pos_right hn3 hx
      rwa [add_mul, one_div_mul_cancel hx.ne', one_mul] at this
    set y := x - 1 / (n : ℚ) with hy
    have hy0 : 0 ≤ y := by
      have := (one_div_le hnpos hx).2 hn1
      simp only [hy]; linarith
    have hyn : y * n = x * n - 1 := by simp only [hy]; field_simp
    have hy1 : y < 1 / n := by
      rw [lt_div_iff₀ hnpos]; linarith
    have hyx : y ≤ x := by
      have : (0 : ℚ) < 1 / n := by positivity
      simp only [hy]; linarith
    rcases hy0.eq_or_lt with h0 | hpos
    · refine ⟨0, fun t _ => ?_⟩
      cases t with
      | zero => rw [hr0, ← h0]
      | succ s => rw [hrs s, ← h0]; exact rem_nonpos _ le_rfl s
    · have hden : (0 : ℚ) < x.den := by exact_mod_cast x.pos
      have hxnd : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
      have hyM : y = ((x.num * n - x.den : ℤ) : ℚ) / ((x.den * n : ℤ) : ℚ) := by
        push_cast
        rw [hxnd, hy]
        field_simp
      have hMq : ((x.num * n - x.den : ℤ) : ℚ) = y * (x.den * n) := by
        rw [hyM]; push_cast; field_simp
      have hMpos : 0 < x.num * n - x.den := by
        have : (0 : ℚ) < ((x.num * n - x.den : ℤ) : ℚ) := by rw [hMq]; positivity
        exact_mod_cast this
      have hMlt : x.num * n - x.den < x.num := by
        have : ((x.num * n - x.den : ℤ) : ℚ) < x.num := by
          push_cast
          rw [hxnd]
          nlinarith [mul_lt_mul_of_pos_left h1 hden]
        exact_mod_cast this
      have hdvd := Rat.num_dvd (x.num * n - x.den) (b := (x.den * n : ℤ))
        (by have : (0 : ℤ) < x.den * n := by
              have : (0 : ℤ) < n := by exact_mod_cast hnpos
              positivity
            exact this.ne')
      rw [Rat.divInt_eq_div, ← hyM] at hdvd
      have hle := Int.le_of_dvd hMpos hdvd
      have hynum := Rat.num_pos.2 hpos
      have hp' : y.num.toNat ≤ p := by omega
      have hA' : ∀ k : ℕ, 1 / y ≤ k → k ∈ A \ {n} := by
        intro k hk
        have hgt : (n : ℚ) < 1 / y := by
          rw [lt_one_div hnpos hpos]; exact hy1
        have hkn : (n : ℚ) < k := lt_of_lt_of_le hgt hk
        refine ⟨hA k (le_trans hn1 hkn.le), ?_⟩
        intro h
        rw [Set.mem_singleton_iff] at h
        rw [h] at hkn
        exact lt_irrefl _ hkn
      obtain ⟨T, hT⟩ := ih (A \ {n}) y hp' hpos (le_trans hyx hx1) hA'
      refine ⟨T + 1, fun t ht => ?_⟩
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [hrs s]
      exact hT s (by omega)

theorem solution : type_of% @Erdos282.erdos_282.variants.fibonacci := by
  intro x hx
  obtain ⟨T, hT⟩ := key x.num.toNat Set.univ x le_rfl hx.1 hx.2.le (fun k _ => trivial)
  exact Filter.eventually_atTop.2 ⟨T, fun t ht => by simpa using hT t ht⟩
end Submission
