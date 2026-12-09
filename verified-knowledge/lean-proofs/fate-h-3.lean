import FATEH.«3»
namespace Submission

theorem sylow_card {G : Type} [Group G] [Finite G] (p m : ℕ) [hp : Fact p.Prime]
    (hG : Nat.card G = p * m) (hm : ¬ p ∣ m) (P : Sylow p G) :
    Nat.card (P : Subgroup G) = p ∧ (P : Subgroup G).index = m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero p)
  have h1 : Nat.card (P : Subgroup G) = p := by
    have e := Sylow.card_eq_multiplicity P
    rw [hG, Nat.factorization_def _ hp.out, padicValNat.mul hp.out.ne_zero hm0, padicValNat_self,
      padicValNat.eq_zero_of_not_dvd hm, add_zero, pow_one] at e
    exact e
  refine ⟨h1, ?_⟩
  have e := (P : Subgroup G).index_mul_card
  rw [h1, hG] at e
  exact Nat.eq_of_mul_eq_mul_right hp.out.pos (e.trans (mul_comm p m))

theorem count_ge {G : Type} [Group G] [Fintype G] [DecidableEq G] (p : ℕ) [hp : Fact p.Prime]
    (hcard : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p) :
    Nat.card (Sylow p G) * (p - 1) ≤ (Finset.univ.filter (fun g : G => orderOf g = p)).card := by
  classical
  have hA : ∀ (P : Sylow p G) (x : G), x ∈ (P : Subgroup G) → x ≠ 1 → orderOf x = p := by
    intro P x hx hne
    have hd := Subgroup.orderOf_dvd_natCard (P : Subgroup G) hx
    rw [hcard P] at hd
    rcases hp.out.eq_one_or_self_of_dvd _ hd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hne
    · exact h
  have hB : ∀ (P Q : Sylow p G) (x : G), x ∈ (P : Subgroup G) → x ∈ (Q : Subgroup G) → x ≠ 1 →
      P = Q := by
    intro P Q x hP hQ hne
    have hx := hA P x hP hne
    have h1 : Subgroup.zpowers x = (P : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hP) (by rw [hcard P, Nat.card_zpowers, hx])
    have h2 : Subgroup.zpowers x = (Q : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hQ) (by rw [hcard Q, Nat.card_zpowers, hx])
    exact Sylow.ext (h1.symm.trans h2)
  letI : Fintype (Sylow p G) := Fintype.ofFinite _
  let F : Sylow p G → Finset G := fun P => (((P : Subgroup G) : Set G).toFinset).erase 1
  have hF : ∀ P, (F P).card = p - 1 := by
    intro P
    rw [Finset.card_erase_of_mem (Set.mem_toFinset.2 (Subgroup.one_mem (P : Subgroup G))),
      Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact congrArg (· - 1) (hcard P)
  have hmemF : ∀ P x, x ∈ F P ↔ x ≠ 1 ∧ x ∈ (P : Subgroup G) := by
    intro P x
    simp [F]
  have hsub : Finset.univ.biUnion F ⊆ Finset.univ.filter (fun g : G => orderOf g = p) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨P, -, hxP⟩ := hx
    rw [hmemF] at hxP
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hA P x hxP.2 hxP.1⟩
  have hcardU : (Finset.univ.biUnion F).card = Nat.card (Sylow p G) * (p - 1) := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun P _ => hF P), Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Nat.card_eq_fintype_card]
    · intro P _ Q _ hPQ
      show Disjoint (F P) (F Q)
      rw [Finset.disjoint_left]
      intro x hxP hxQ
      rw [hmemF] at hxP hxQ
      exact hPQ (hB P Q x hxP.2 hxQ.2 hxP.1)
  rw [← hcardU]
  exact Finset.card_le_card hsub

theorem solution : type_of% @not_isSimpleGroup_of_card_eq_3393 := by
  intro G _ h hs
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
  classical
  letI : Fintype G := Fintype.ofFinite G
  haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have key : ∀ (p m : ℕ) [Fact p.Prime], Nat.card G = p * m → ¬ p ∣ m → 1 < m →
      Nat.card (Sylow p G) ≠ 1 := by
    intro p m _ hG hm hm1 h1
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    haveI : Subsingleton (Sylow p G) := by
      rw [Nat.card_eq_one_iff_unique] at h1
      exact h1.1
    have hn := P.normal_of_subsingleton
    obtain ⟨hcard, -⟩ := sylow_card p m hG hm P
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hn with hb | ht
    · rw [hb, Subgroup.card_bot] at hcard
      exact (Fact.out : p.Prime).one_lt.ne hcard
    · rw [ht, Subgroup.card_top, hG] at hcard
      have e : p * m = p * 1 := by rw [hcard, mul_one]
      have := Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos e
      omega
  have n29 : Nat.card (Sylow 29 G) = 117 := by
    obtain ⟨P⟩ : Nonempty (Sylow 29 G) := inferInstance
    have hd := Sylow.card_dvd_index P
    rw [(sylow_card 29 117 (by omega) (by norm_num) P).2] at hd
    have hmod := card_sylow_modEq_one 29 G
    have hne := key 29 117 (by omega) (by norm_num) (by norm_num)
    unfold Nat.ModEq at hmod
    generalize Nat.card (Sylow 29 G) = n at hd hmod hne ⊢
    obtain ⟨c, hc⟩ := hd
    have hn30 : 30 ≤ n := by omega
    have hc3 : c ≤ 3 := by nlinarith
    interval_cases c <;> omega
  have n13 : Nat.card (Sylow 13 G) = 261 := by
    obtain ⟨P⟩ : Nonempty (Sylow 13 G) := inferInstance
    have hd := Sylow.card_dvd_index P
    rw [(sylow_card 13 261 (by omega) (by norm_num) P).2] at hd
    have hmod := card_sylow_modEq_one 13 G
    have hne := key 13 261 (by omega) (by norm_num) (by norm_num)
    unfold Nat.ModEq at hmod
    generalize Nat.card (Sylow 13 G) = n at hd hmod hne ⊢
    obtain ⟨c, hc⟩ := hd
    have hn14 : 14 ≤ n := by omega
    have hc18 : c ≤ 18 := by nlinarith
    interval_cases c <;> omega
  have c29 := count_ge (G := G) 29 (fun P => (sylow_card 29 117 (by omega) (by norm_num) P).1)
  have c13 := count_ge (G := G) 13 (fun P => (sylow_card 13 261 (by omega) (by norm_num) P).1)
  rw [n29] at c29
  rw [n13] at c13
  have hdisj : Disjoint (Finset.univ.filter (fun g : G => orderOf g = 29))
      (Finset.univ.filter (fun g : G => orderOf g = 13)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have hu := Finset.card_le_univ ((Finset.univ.filter (fun g : G => orderOf g = 29)) ∪
    (Finset.univ.filter (fun g : G => orderOf g = 13)))
  have hi := Finset.card_union_add_card_inter (Finset.univ.filter (fun g : G => orderOf g = 29))
    (Finset.univ.filter (fun g : G => orderOf g = 13))
  rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj, Finset.card_empty] at hi
  rw [← Nat.card_eq_fintype_card, h] at hu
  omega

end Submission
