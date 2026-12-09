import FormalConjectures.ErdosProblems.«1074»
namespace Submission
open Nat
theorem solution : type_of% @Erdos1074.erdos_1074.variants.EHSNumbers_init := by
  classical
  have key : ∀ {p a b : ℕ}, p.Prime → a.Prime → b.Prime → p ∣ a * b → p = a ∨ p = b := by
    intro p a b hp ha hb h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp ha).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hb).mp h)
  have one : ∀ {p q : ℕ}, p.Prime → q.Prime → p ∣ q → p = q :=
    fun hp hq h => (Nat.prime_dvd_prime_iff_eq hp hq).mp h
  have yes : ∀ m p : ℕ, 1 ≤ m → p.Prime → ¬ p ≡ 1 [MOD m] → p ∣ m ! + 1 →
      m ∈ Erdos1074.EHSNumbers := fun m p h1 hp hn hd => ⟨h1, p, hp, hn, hd⟩
  -- membership of every m ≤ 17
  have h0 : 0 ∉ Erdos1074.EHSNumbers := fun h => absurd h.1 (by norm_num)
  have h1 : 1 ∉ Erdos1074.EHSNumbers := fun ⟨_, p, _, hn, _⟩ => hn (Nat.modEq_one)
  have h2 : 2 ∉ Erdos1074.EHSNumbers := by
    rintro ⟨-, p, hp, hn, hd⟩
    rw [show 2 ! + 1 = 3 by decide] at hd
    obtain rfl := one hp (by norm_num) hd; exact hn (by decide)
  have h3 : 3 ∉ Erdos1074.EHSNumbers := by
    rintro ⟨-, p, hp, hn, hd⟩
    rw [show 3 ! + 1 = 7 by decide] at hd
    obtain rfl := one hp (by norm_num) hd; exact hn (by decide)
  have h4 : 4 ∉ Erdos1074.EHSNumbers := by
    rintro ⟨-, p, hp, hn, hd⟩
    rw [show 4 ! + 1 = 5 * 5 by decide] at hd
    rcases key hp (by norm_num) (by norm_num) hd with rfl | rfl <;> exact hn (by decide)
  have h5 : 5 ∉ Erdos1074.EHSNumbers := by
    rintro ⟨-, p, hp, hn, hd⟩
    rw [show 5 ! + 1 = 11 * 11 by decide] at hd
    rcases key hp (by norm_num) (by norm_num) hd with rfl | rfl <;> exact hn (by decide)
  have h6 : 6 ∉ Erdos1074.EHSNumbers := by
    rintro ⟨-, p, hp, hn, hd⟩
    rw [show 6 ! + 1 = 7 * 103 by decide] at hd
    rcases key hp (by norm_num) (by norm_num) hd with rfl | rfl <;> exact hn (by decide)
  have h7 : 7 ∉ Erdos1074.EHSNumbers := by
    rintro ⟨-, p, hp, hn, hd⟩
    rw [show 7 ! + 1 = 71 * 71 by decide] at hd
    rcases key hp (by norm_num) (by norm_num) hd with rfl | rfl <;> exact hn (by decide)
  have h8 : 8 ∈ Erdos1074.EHSNumbers :=
    yes 8 61 (by norm_num) (by norm_num) (by decide) (by norm_num [Nat.factorial])
  have h9 : 9 ∈ Erdos1074.EHSNumbers :=
    yes 9 71 (by norm_num) (by norm_num) (by decide) (by norm_num [Nat.factorial])
  have h10 : 10 ∉ Erdos1074.EHSNumbers := by
    rintro ⟨-, p, hp, hn, hd⟩
    rw [show 10 ! + 1 = 11 * 329891 by norm_num [Nat.factorial]] at hd
    rcases key hp (by norm_num) (by norm_num) hd with rfl | rfl <;> exact hn (by decide)
  have h11 : 11 ∉ Erdos1074.EHSNumbers := by
    rintro ⟨-, p, hp, hn, hd⟩
    rw [show 11 ! + 1 = 39916801 by norm_num [Nat.factorial]] at hd
    obtain rfl := one hp (by norm_num) hd; exact hn (by decide)
  have h12 : 12 ∉ Erdos1074.EHSNumbers := by
    rintro ⟨-, p, hp, hn, hd⟩
    rw [show 12 ! + 1 = (13 * 13) * 2834329 by norm_num [Nat.factorial]] at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · rcases key hp (by norm_num) (by norm_num) h with rfl | rfl <;> exact hn (by decide)
    · obtain rfl := one hp (by norm_num) h; exact hn (by decide)
  have h13 : 13 ∈ Erdos1074.EHSNumbers :=
    yes 13 83 (by norm_num) (by norm_num) (by decide) (by norm_num [Nat.factorial])
  have h14 : 14 ∈ Erdos1074.EHSNumbers :=
    yes 14 23 (by norm_num) (by norm_num) (by decide) (by norm_num [Nat.factorial])
  have h15 : 15 ∈ Erdos1074.EHSNumbers :=
    yes 15 59 (by norm_num) (by norm_num) (by decide) (by norm_num [Nat.factorial])
  have h16 : 16 ∈ Erdos1074.EHSNumbers :=
    yes 16 61 (by norm_num) (by norm_num) (by decide) (by norm_num [Nat.factorial])
  have h17 : 17 ∈ Erdos1074.EHSNumbers :=
    yes 17 661 (by norm_num) (by norm_num) (by decide) (by norm_num [Nat.factorial])
  -- counts and nth values
  have hf : ∀ n ≤ 18, (Finset.range n).filter (· ∈ Erdos1074.EHSNumbers) =
      (Finset.range n).filter (· ∈ ({8, 9, 13, 14, 15, 16, 17} : Finset ℕ)) := by
    intro n hn
    apply Finset.filter_congr
    intro x hx
    have : x < 18 := by simp at hx; omega
    interval_cases x <;>
      first | exact iff_of_false ‹_› (by decide) | exact iff_of_true ‹_› (by decide)
  have cnt : ∀ n ≤ 18, count (· ∈ Erdos1074.EHSNumbers) n =
      ((Finset.range n).filter (· ∈ ({8, 9, 13, 14, 15, 16, 17} : Finset ℕ))).card := by
    intro n hn; rw [Nat.count_eq_card_filter_range, hf n hn]
  have nt : ∀ n, n ∈ Erdos1074.EHSNumbers → n ≤ 18 →
      nth (· ∈ Erdos1074.EHSNumbers)
        ((Finset.range n).filter (· ∈ ({8, 9, 13, 14, 15, 16, 17} : Finset ℕ))).card = n := by
    intro n hm hn; rw [← cnt n hn]; exact Nat.nth_count hm
  have n0 := nt 8 h8 (by norm_num)
  have n1 := nt 9 h9 (by norm_num)
  have n2 := nt 13 h13 (by norm_num)
  have n3 := nt 14 h14 (by norm_num)
  have n4 := nt 15 h15 (by norm_num)
  have n5 := nt 16 h16 (by norm_num)
  have n6 := nt 17 h17 (by norm_num)
  rw [show ((Finset.range 8).filter (· ∈ ({8, 9, 13, 14, 15, 16, 17} : Finset ℕ))).card = 0 by decide] at n0
  rw [show ((Finset.range 9).filter (· ∈ ({8, 9, 13, 14, 15, 16, 17} : Finset ℕ))).card = 1 by decide] at n1
  rw [show ((Finset.range 13).filter (· ∈ ({8, 9, 13, 14, 15, 16, 17} : Finset ℕ))).card = 2 by decide] at n2
  rw [show ((Finset.range 14).filter (· ∈ ({8, 9, 13, 14, 15, 16, 17} : Finset ℕ))).card = 3 by decide] at n3
  rw [show ((Finset.range 15).filter (· ∈ ({8, 9, 13, 14, 15, 16, 17} : Finset ℕ))).card = 4 by decide] at n4
  rw [show ((Finset.range 16).filter (· ∈ ({8, 9, 13, 14, 15, 16, 17} : Finset ℕ))).card = 5 by decide] at n5
  rw [show ((Finset.range 17).filter (· ∈ ({8, 9, 13, 14, 15, 16, 17} : Finset ℕ))).card = 6 by decide] at n6
  rw [show Set.Icc 0 6 = ({0, 1, 2, 3, 4, 5, 6} : Set ℕ) by ext x; simp; omega]
  simp only [Set.image_insert_eq, Set.image_singleton]
  change ({nth (· ∈ Erdos1074.EHSNumbers) 0, nth (· ∈ Erdos1074.EHSNumbers) 1,
    nth (· ∈ Erdos1074.EHSNumbers) 2, nth (· ∈ Erdos1074.EHSNumbers) 3,
    nth (· ∈ Erdos1074.EHSNumbers) 4, nth (· ∈ Erdos1074.EHSNumbers) 5,
    nth (· ∈ Erdos1074.EHSNumbers) 6} : Set ℕ) = _
  rw [n0, n1, n2, n3, n4, n5, n6]
end Submission
