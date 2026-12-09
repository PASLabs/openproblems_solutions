import FormalConjectures.ErdosProblems.«1028»
namespace Submission

def hh (f : ℕ → ℕ → ℤ) (x y : ℕ) : ℤ := if x < y then f x y else 0

def SS (f : ℕ → ℕ → ℤ) (X : Finset ℕ) : ℤ := ∑ x ∈ X, ∑ y ∈ X, hh f x y

def gg (f : ℕ → ℕ → ℤ) (a x : ℕ) : ℤ := hh f a x + hh f x a

lemma imb_eq (f : ℕ → ℕ → ℤ) (X : Finset ℕ) : Erdos1028.imbalance f X = |SS f X| := by
  unfold Erdos1028.imbalance SS hh
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_filter]

lemma gg_self (f : ℕ → ℕ → ℤ) (a : ℕ) : gg f a a = 0 := by simp [gg, hh]

lemma gg_comm (f : ℕ → ℕ → ℤ) (a b : ℕ) : gg f a b = gg f b a := by
  simp only [gg]; ring

lemma gg_pm (f : ℕ → ℕ → ℤ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (a b : ℕ) (hab : a ≠ b) :
    gg f a b = 1 ∨ gg f a b = -1 := by
  rcases lt_or_gt_of_ne hab with h | h
  · have : ¬ b < a := by omega
    simp only [gg, hh, h, this, if_true, if_false, add_zero]; exact hf a b
  · have : ¬ a < b := by omega
    simp only [gg, hh, h, this, if_true, if_false, zero_add]; exact hf b a

lemma SS_insert (f : ℕ → ℕ → ℤ) (X : Finset ℕ) (a : ℕ) (ha : a ∉ X) :
    SS f (insert a X) = SS f X + ∑ x ∈ X, gg f a x := by
  simp only [SS, gg, Finset.sum_insert ha, Finset.sum_add_distrib]
  simp [hh]
  ring

lemma double (f : ℕ → ℕ → ℤ) (Q : Finset ℕ) :
    ∑ y ∈ Q, ∑ x ∈ Q, gg f y x = 2 * SS f Q := by
  simp only [gg, Finset.sum_add_distrib, SS]
  rw [Finset.sum_comm (f := fun y x => hh f x y)]
  ring

lemma tight (f : ℕ → ℕ → ℤ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (P : Finset ℕ) (m : ℕ)
    (hm : 2 ≤ m) (hc : P.card = 2 * m)
    (hb : ∀ X ⊆ P, -(m : ℤ) ≤ SS f X ∧ SS f X + X.card ≤ m) : False := by
  have hSP : SS f P = -m := by
    have := hb P le_rfl
    rw [hc] at this; push_cast at this; linarith
  have hE : ∀ y ∈ P, SS f P = SS f (P.erase y) + ∑ x ∈ P, gg f y x := by
    intro y hy
    have h1 := SS_insert f (P.erase y) y (Finset.notMem_erase y P)
    rw [Finset.insert_erase hy, Finset.sum_erase _ (gg_self f y)] at h1
    exact h1
  have hcard1 : ∀ y ∈ P, ((P.erase y).card : ℤ) + 1 = 2 * m := by
    intro y hy
    have := Finset.card_erase_add_one hy
    rw [hc] at this; exact_mod_cast this
  have hD1 : ∀ y ∈ P, -1 ≤ ∑ x ∈ P, gg f y x := by
    intro y hy
    have h1 := (hb (P.erase y) (Finset.erase_subset y P)).2
    have h2 := hE y hy
    have h3 := hcard1 y hy
    linarith
  have hsum : ∑ y ∈ P, (∑ x ∈ P, gg f y x + 1) = 0 := by
    rw [Finset.sum_add_distrib, double, hSP]; simp [hc]
  have hall : ∀ y ∈ P, ∑ x ∈ P, gg f y x = -1 := by
    intro y hy
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun z hz => by linarith [hD1 z hz])).mp hsum y hy
    linarith
  have hne : P.Nonempty := by
    rw [← Finset.card_pos, hc]; omega
  obtain ⟨y, hy⟩ := hne
  have hpair : ∀ y' ∈ P.erase y, gg f y' y = -1 := by
    intro y' hy'
    have hne' : y' ≠ y := Finset.ne_of_mem_erase hy'
    have hy'P : y' ∈ P := Finset.mem_of_mem_erase hy'
    have h1 := SS_insert f ((P.erase y).erase y') y' (Finset.notMem_erase y' _)
    rw [Finset.insert_erase hy', Finset.sum_erase_eq_sub hy'] at h1
    rw [Finset.sum_erase_eq_sub hy] at h1
    have h2 := (hb ((P.erase y).erase y')
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))).2
    have h3 : (((P.erase y).erase y').card : ℤ) + 1 = (P.erase y).card := by
      exact_mod_cast Finset.card_erase_add_one hy'
    have h4 := hcard1 y hy
    have h5 := hE y hy
    have h6 := hall y hy
    have h7 := hall y' hy'P
    have h8 := gg_self f y'
    rcases gg_pm f hf y' y hne' with h | h
    · rw [h] at h1; linarith
    · exact h
  have hDy : ∑ x ∈ P, gg f y x = -((P.erase y).card : ℤ) := by
    rw [← Finset.sum_erase _ (gg_self f y)]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [gg_comm, hpair x hx]; simp
  have := hall y hy
  have h4 := hcard1 y hy
  have : (m : ℤ) = 1 := by linarith
  omega

lemma main (f : ℕ → ℕ → ℤ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (m n : ℕ)
    (hb : ∀ X ⊆ Finset.Icc 1 n, |SS f X| ≤ m) (hn : 6 ≤ n) : n ≤ 4 * m := by
  set T := (Finset.Icc 1 n).erase 1 with hT
  set P := T.filter (fun x => gg f 1 x = 1) with hP
  set M := T.filter (fun x => ¬ gg f 1 x = 1) with hM
  have hTc : T.card + 1 = n := by
    rw [hT, Finset.card_erase_add_one (by simp; omega)]; simp
  have hPM : P.card + M.card = T.card := Finset.card_filter_add_card_filter_not _
  have hPT : P ⊆ T := Finset.filter_subset _ _
  have hMT : M ⊆ T := Finset.filter_subset _ _
  have hTI : T ⊆ Finset.Icc 1 n := Finset.erase_subset _ _
  have h1I : (1 : ℕ) ∈ Finset.Icc 1 n := by simp; omega
  have bnd : ∀ X ⊆ T, ∀ c : ℤ, (∀ x ∈ X, gg f 1 x = c) →
      |SS f X| ≤ m ∧ |SS f X + c * X.card| ≤ m := by
    intro X hX c hc
    have h1 : (1 : ℕ) ∉ X := fun h => by simpa [hT] using hX h
    have h2 := SS_insert f X 1 h1
    have h3 : ∑ x ∈ X, gg f 1 x = c * X.card := by
      rw [Finset.sum_congr rfl hc]; simp; ring
    rw [h3] at h2
    refine ⟨hb X (hX.trans hTI), ?_⟩
    rw [← h2]
    apply hb
    exact Finset.insert_subset h1I (hX.trans hTI)
  have bP : ∀ X ⊆ P, -(m : ℤ) ≤ SS f X ∧ SS f X + X.card ≤ m := by
    intro X hX
    have := bnd X (hX.trans hPT) 1 (fun x hx => (Finset.mem_filter.mp (hX hx)).2)
    rw [abs_le, abs_le] at this
    constructor <;> linarith [this.1.1, this.2.2]
  have bM : ∀ X ⊆ M, (SS f X) ≤ m ∧ -(m : ℤ) ≤ SS f X - X.card := by
    intro X hX
    have := bnd X (hX.trans hMT) (-1) (fun x hx => by
      have hx' := Finset.mem_filter.mp (hX hx)
      have hx1 : x ≠ 1 := Finset.ne_of_mem_erase hx'.1
      rcases gg_pm f hf 1 x (Ne.symm hx1) with h | h
      · exact absurd h hx'.2
      · exact h)
    rw [abs_le, abs_le] at this
    constructor <;> linarith [this.1.2, this.2.1]
  have cP : P.card ≤ 2 * m := by
    have := bP P le_rfl
    have : (P.card : ℤ) ≤ 2 * m := by linarith [this.1, this.2]
    exact_mod_cast this
  have cM : M.card ≤ 2 * m := by
    have := bM M le_rfl
    have : (M.card : ℤ) ≤ 2 * m := by linarith [this.1, this.2]
    exact_mod_cast this
  by_contra hcon
  exact tight f hf P m (by omega) (by omega) bP

theorem solution : type_of% @Erdos1028.erdos_1028.variants.lower_bound := by
  rw [Filter.eventually_atTop]
  refine ⟨6, fun n hn => ?_⟩
  have hne : Set.Nonempty {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Finset.Icc 1 n, Erdos1028.imbalance f X ≤ (m : ℤ)} := by
    refine ⟨(Finset.Icc 1 n).powerset.sup
      (fun X => (Erdos1028.imbalance (fun _ _ => 1) X).toNat), fun _ _ => 1,
      fun _ _ => Or.inl rfl, fun X hX => ?_⟩
    refine (Int.self_le_toNat _).trans ?_
    exact_mod_cast Finset.le_sup (f := fun X => (Erdos1028.imbalance (fun _ _ => 1) X).toNat)
      (Finset.mem_powerset.mpr hX)
  obtain ⟨f, hf, hb⟩ := Nat.sInf_mem hne
  have key := main f hf _ n (fun X hX => by rw [← imb_eq]; exact hb X hX) hn
  unfold Erdos1028.H
  have : (n : ℝ) ≤ 4 * (sInf {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Finset.Icc 1 n, Erdos1028.imbalance f X ≤ (m : ℤ)} : ℕ) := by exact_mod_cast key
  linarith

end Submission
