import FormalConjectures.ErdosProblems.«1026»
namespace Submission

open Erdos1026 Filter

private noncomputable def insertLt (x : ℝ) : List ℝ → List ℝ
  | [] => [x]
  | a :: t =>
    if x < a then x :: a :: t
    else if x = a then a :: t
    else a :: insertLt x t

private lemma mem_insertLt {x y : ℝ} : ∀ {l : List ℝ}, y ∈ insertLt x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insertLt]
  | a :: t => by
    unfold insertLt
    split_ifs with h1 h2
    · simp [or_assoc]
    · subst h2; simp
    · simp only [List.mem_cons, mem_insertLt]; tauto

private lemma pairwise_insertLt {x : ℝ} :
    ∀ {l : List ℝ}, l.Pairwise (· < ·) → (insertLt x l).Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | a :: t, h => by
    unfold insertLt
    rcases List.pairwise_cons.mp h with ⟨ha, ht⟩
    split_ifs with h1 h2
    · refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact h1
      · exact lt_trans h1 (ha y hyt)
    · exact h
    · refine List.pairwise_cons.mpr ⟨?_, pairwise_insertLt ht⟩
      intro y hy
      rcases (mem_insertLt.mp hy) with rfl | hyt
      · exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      · exact ha y hyt

private noncomputable def sortedOfList : List ℝ → List ℝ
  | [] => []
  | x :: t => insertLt x (sortedOfList t)

private lemma mem_sortedOfList {y : ℝ} : ∀ {l : List ℝ}, y ∈ sortedOfList l ↔ y ∈ l
  | [] => by simp [sortedOfList]
  | x :: t => by simp [sortedOfList, mem_insertLt, mem_sortedOfList]

private lemma pairwise_sortedOfList : ∀ {l : List ℝ}, (sortedOfList l).Pairwise (· < ·)
  | [] => List.Pairwise.nil
  | _ :: _ => pairwise_insertLt pairwise_sortedOfList

private def segs : List ℝ → List (ℝ × ℝ)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: segs (b :: t)

private lemma segs_lt : ∀ {l : List ℝ}, l.Pairwise (· < ·) → ∀ pq ∈ segs l, pq.1 < pq.2
  | [], _, pq, hpq => by simp [segs] at hpq
  | [_], _, pq, hpq => by simp [segs] at hpq
  | _ :: b :: t, h, pq, hpq => by
    rcases List.pairwise_cons.mp h with ⟨hab, hbt⟩
    rcases List.mem_cons.mp hpq with rfl | hmem
    · exact hab b (by simp)
    · exact segs_lt hbt pq hmem

private lemma segs_snd_gt_head : ∀ {x : ℝ} {l : List ℝ}, (x :: l).Pairwise (· < ·) →
    ∀ pq ∈ segs (x :: l), x < pq.2
  | _, [], _, _, hpq => by simp [segs] at hpq
  | _, y :: _, h, pq, hpq => by
    rcases List.pairwise_cons.mp h with ⟨hx, hyt⟩
    rcases List.mem_cons.mp hpq with rfl | hmem
    · exact hx y (by simp)
    · exact lt_trans (hx y (by simp)) (segs_snd_gt_head hyt pq hmem)

private lemma segs_sum_Ioc : ∀ {l : List ℝ}, l.Pairwise (· < ·) →
    ∀ {c d : ℝ}, c ∈ l → d ∈ l → c ≤ d →
    ((segs l).map (fun pq => if pq.2 ∈ Set.Ioc c d then pq.2 - pq.1 else 0)).sum = d - c
  | [], _, c, _, hc, _, _ => by simp at hc
  | [a], _, c, d, hc, hd, _ => by
    simp at hc hd
    subst hc; subst hd
    simp [segs]
  | a :: b :: t, h, c, d, hc, hd, hcd => by
    rcases List.pairwise_cons.mp h with ⟨ha, hbt⟩
    have hab : a < b := ha b (by simp)
    have hge_b : ∀ z ∈ b :: t, b ≤ z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hbt).1 z hzt)
    rcases List.mem_cons.mp hc with hca | hct
    · rcases List.mem_cons.mp hd with hda | hdt
      · rw [hca, hda]
        have hzero : ∀ pq : ℝ × ℝ, (if pq.2 ∈ Set.Ioc a a then pq.2 - pq.1 else 0) = 0 :=
          fun pq => if_neg (fun ⟨h1, h2⟩ => absurd h1 (not_lt.mpr h2))
        simp_rw [hzero]
        have hsum0 : ∀ l : List (ℝ × ℝ), (l.map (fun _ => (0 : ℝ))).sum = 0 := by
          intro l; induction l <;> simp [*]
        rw [hsum0, sub_self]
      · rw [hca]
        have hbd : b ≤ d := hge_b d hdt
        have hmem : b ∈ Set.Ioc a d := ⟨hab, hbd⟩
        simp only [segs, List.map_cons, List.sum_cons, if_pos hmem]
        have hmap : List.map (fun pq => if pq.2 ∈ Set.Ioc a d then pq.2 - pq.1 else 0) (segs (b :: t)) =
            List.map (fun pq => if pq.2 ∈ Set.Ioc b d then pq.2 - pq.1 else 0) (segs (b :: t)) := by
          apply List.map_congr_left
          intro pq hpq
          have hb_lt : b < pq.2 := segs_snd_gt_head hbt pq hpq
          have ha_lt : a < pq.2 := lt_trans hab hb_lt
          simp only [Set.mem_Ioc, ha_lt, hb_lt, true_and]
        rw [hmap]
        have ih := segs_sum_Ioc hbt (by simp : b ∈ b :: t) hdt hbd
        linarith
    · have hbc : b ≤ c := hge_b c hct
      have hdt : d ∈ b :: t := by
        rcases List.mem_cons.mp hd with hda | hdt
        · rw [hda] at hcd
          exact absurd (lt_of_lt_of_le hab hbc) (not_lt.mpr hcd)
        · exact hdt
      have hnot : b ∉ Set.Ioc c d := fun ⟨h1, _⟩ => absurd h1 (not_lt.mpr hbc)
      simp only [segs, List.map_cons, List.sum_cons, if_neg hnot, zero_add]
      exact segs_sum_Ioc hbt hct hdt hcd

private lemma sum_finset_list {α ι : Type*} (s : Finset ι) (l : List α) (g : ι → α → ℝ) :
    ∑ i ∈ s, (l.map (g i)).sum = (l.map (fun x => ∑ i ∈ s, g i x)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [Finset.sum_add_distrib, ih]

private lemma list_sum_mul {α : Type*} (l : List α) (g : α → ℝ) (r : ℝ) :
    (l.map g).sum * r = (l.map (fun x => g x * r)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [add_mul, ih]

private lemma mul_list_sum {β : Type*} (r : ℝ) (l : List β) (g : β → ℝ) :
    r * (l.map g).sum = (l.map (fun y => r * g y)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [mul_add, ih]

private lemma list_sum_le_list_sum {α : Type*} (l : List α) (g1 g2 : α → ℝ)
    (h : ∀ x ∈ l, g1 x ≤ g2 x) : (l.map g1).sum ≤ (l.map g2).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private lemma sum_mul_le_of_disjoint_Ioc {n : ℕ}
    (c d e f : Fin n → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ i, 0 ≤ c i) (hcd : ∀ i, c i ≤ d i) (hd : ∀ i, d i ≤ M)
    (he : ∀ i, 0 ≤ e i) (hef : ∀ i, e i ≤ f i) (hf : ∀ i, f i ≤ M)
    (hdisj : ∀ i j : Fin n, i ≠ j →
      Disjoint (Set.Ioc (c i) (d i)) (Set.Ioc (c j) (d j)) ∨
      Disjoint (Set.Ioc (e i) (f i)) (Set.Ioc (e j) (f j))) :
    ∑ i : Fin n, (d i - c i) * (f i - e i) ≤ M * M := by
  let la := sortedOfList (0 :: M :: (List.finRange n).map c ++ (List.finRange n).map d)
  let lb := sortedOfList (0 :: M :: (List.finRange n).map e ++ (List.finRange n).map f)
  have hla : la.Pairwise (· < ·) := pairwise_sortedOfList
  have hlb : lb.Pairwise (· < ·) := pairwise_sortedOfList
  have h0a : (0 : ℝ) ∈ la := mem_sortedOfList.mpr (by simp)
  have hMa : M ∈ la := mem_sortedOfList.mpr (by simp)
  have h0b : (0 : ℝ) ∈ lb := mem_sortedOfList.mpr (by simp)
  have hMb : M ∈ lb := mem_sortedOfList.mpr (by simp)
  have hca : ∀ i, c i ∈ la := fun i => mem_sortedOfList.mpr (by simp)
  have hda : ∀ i, d i ∈ la := fun i => mem_sortedOfList.mpr (by simp)
  have heb : ∀ i, e i ∈ lb := fun i => mem_sortedOfList.mpr (by simp)
  have hfb : ∀ i, f i ∈ lb := fun i => mem_sortedOfList.mpr (by simp)
  let pa := segs la
  let pb := segs lb
  have h_eq_i : ∀ i : Fin n, (d i - c i) * (f i - e i) =
      (pa.map (fun pq => (pb.map (fun uv =>
        if pq.2 ∈ Set.Ioc (c i) (d i) ∧ uv.2 ∈ Set.Ioc (e i) (f i)
        then (pq.2 - pq.1) * (uv.2 - uv.1) else 0)).sum)).sum := by
    intro i
    rw [← segs_sum_Ioc hla (hca i) (hda i) (hcd i)]
    rw [← segs_sum_Ioc hlb (heb i) (hfb i) (hef i)]
    rw [list_sum_mul]
    congr 1; apply List.map_congr_left
    intro pq _
    rw [mul_list_sum]
    congr 1; apply List.map_congr_left
    intro uv _
    by_cases h1 : pq.2 ∈ Set.Ioc (c i) (d i) <;>
    by_cases h2 : uv.2 ∈ Set.Ioc (e i) (f i) <;>
    simp [h1, h2]
  have h_sum_eq : ∑ i : Fin n, (d i - c i) * (f i - e i) =
      (pa.map (fun pq => (pb.map (fun uv => ∑ i : Fin n,
        if pq.2 ∈ Set.Ioc (c i) (d i) ∧ uv.2 ∈ Set.Ioc (e i) (f i)
        then (pq.2 - pq.1) * (uv.2 - uv.1) else 0)).sum)).sum := by
    simp_rw [h_eq_i, sum_finset_list]
  have h_le : (pa.map (fun pq => (pb.map (fun uv => ∑ i : Fin n,
        if pq.2 ∈ Set.Ioc (c i) (d i) ∧ uv.2 ∈ Set.Ioc (e i) (f i)
        then (pq.2 - pq.1) * (uv.2 - uv.1) else 0)).sum)).sum ≤
      (pa.map (fun pq => (pb.map (fun uv =>
        if pq.2 ∈ Set.Ioc 0 M ∧ uv.2 ∈ Set.Ioc 0 M
        then (pq.2 - pq.1) * (uv.2 - uv.1) else 0)).sum)).sum := by
    apply list_sum_le_list_sum
    intro pq hpq
    apply list_sum_le_list_sum
    intro uv huv
    have hpq_lt : 0 < pq.2 - pq.1 := sub_pos.mpr (segs_lt hla pq hpq)
    have huv_lt : 0 < uv.2 - uv.1 := sub_pos.mpr (segs_lt hlb uv huv)
    have harea : 0 ≤ (pq.2 - pq.1) * (uv.2 - uv.1) := mul_nonneg hpq_lt.le huv_lt.le
    by_cases hex : ∃ i : Fin n, pq.2 ∈ Set.Ioc (c i) (d i) ∧ uv.2 ∈ Set.Ioc (e i) (f i)
    · rcases hex with ⟨i0, hi0a, hi0b⟩
      have huniq : ∀ j : Fin n, j ≠ i0 →
          ¬ (pq.2 ∈ Set.Ioc (c j) (d j) ∧ uv.2 ∈ Set.Ioc (e j) (f j)) := by
        intro j hj ⟨hja, hjb⟩
        rcases hdisj i0 j hj.symm with hda' | hdb'
        · exact Set.disjoint_left.mp hda' hi0a hja
        · exact Set.disjoint_left.mp hdb' hi0b hjb
      rw [Finset.sum_eq_single i0]
      · rw [if_pos ⟨hi0a, hi0b⟩]
        have hm1 : pq.2 ∈ Set.Ioc 0 M :=
          ⟨lt_of_le_of_lt (hc i0) hi0a.1, le_trans hi0a.2 (hd i0)⟩
        have hm2 : uv.2 ∈ Set.Ioc 0 M :=
          ⟨lt_of_le_of_lt (he i0) hi0b.1, le_trans hi0b.2 (hf i0)⟩
        rw [if_pos ⟨hm1, hm2⟩]
      · intro j _ hj
        rw [if_neg (huniq j hj)]
      · intro hni
        exact absurd (Finset.mem_univ i0) hni
    · push_neg at hex
      have h0 : ∑ i : Fin n,
          (if pq.2 ∈ Set.Ioc (c i) (d i) ∧ uv.2 ∈ Set.Ioc (e i) (f i)
          then (pq.2 - pq.1) * (uv.2 - uv.1) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg]
        intro hmem
        exact hex i hmem.1 hmem.2
      rw [h0]
      split_ifs
      · exact harea
      · exact le_rfl
  have h_rhs : (pa.map (fun pq => (pb.map (fun uv =>
        if pq.2 ∈ Set.Ioc 0 M ∧ uv.2 ∈ Set.Ioc 0 M
        then (pq.2 - pq.1) * (uv.2 - uv.1) else 0)).sum)).sum = M * M := by
    have hM1 := segs_sum_Ioc hla h0a hMa hM
    have hM2 := segs_sum_Ioc hlb h0b hMb hM
    rw [sub_zero] at hM1 hM2
    calc (pa.map (fun pq => (pb.map (fun uv =>
          if pq.2 ∈ Set.Ioc 0 M ∧ uv.2 ∈ Set.Ioc 0 M
          then (pq.2 - pq.1) * (uv.2 - uv.1) else 0)).sum)).sum
        = (pa.map (fun pq => (pb.map (fun uv =>
          (if pq.2 ∈ Set.Ioc 0 M then pq.2 - pq.1 else 0) *
          (if uv.2 ∈ Set.Ioc 0 M then uv.2 - uv.1 else 0))).sum)).sum := by
            congr 1; apply List.map_congr_left; intro pq _
            congr 1; apply List.map_congr_left; intro uv _
            by_cases h1 : pq.2 ∈ Set.Ioc 0 M <;>
            by_cases h2 : uv.2 ∈ Set.Ioc 0 M <;>
            simp [h1, h2]
      _ = (pa.map (fun pq => if pq.2 ∈ Set.Ioc 0 M then pq.2 - pq.1 else 0)).sum *
          (pb.map (fun uv => if uv.2 ∈ Set.Ioc 0 M then uv.2 - uv.1 else 0)).sum := by
            rw [list_sum_mul]
            congr 1; apply List.map_congr_left; intro pq _
            rw [mul_list_sum]
      _ = M * M := by rw [hM1, hM2]
  linarith

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, x i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have h1 : ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (x i ^ 2 - 2 * x i * x j + x j ^ 2) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (x i ^ 2 - 2 * x i * x j + x j ^ 2) =
      2 * (s.card : ℝ) * (∑ i ∈ s, x i ^ 2) - 2 * (∑ i ∈ s, x i) ^ 2 := by
    have hadd : ∑ i ∈ s, ∑ j ∈ s, (x i ^ 2 - 2 * x i * x j + x j ^ 2) =
        (∑ i ∈ s, ∑ j ∈ s, x i ^ 2) - (∑ i ∈ s, ∑ j ∈ s, 2 * x i * x j) +
        (∑ i ∈ s, ∑ j ∈ s, x j ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ha : ∑ i ∈ s, ∑ _j ∈ s, x i ^ 2 = (s.card : ℝ) * ∑ i ∈ s, x i ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hb : ∑ _i ∈ s, ∑ j ∈ s, x j ^ 2 = (s.card : ℝ) * ∑ j ∈ s, x j ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hm : ∑ i ∈ s, ∑ j ∈ s, 2 * x i * x j = 2 * (∑ i ∈ s, x i) ^ 2 := by
      calc ∑ i ∈ s, ∑ j ∈ s, 2 * x i * x j
          = ∑ i ∈ s, (2 * x i) * (∑ j ∈ s, x j) :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
        _ = (∑ i ∈ s, 2 * x i) * (∑ j ∈ s, x j) := by rw [Finset.sum_mul]
        _ = 2 * (∑ i ∈ s, x i) ^ 2 := by rw [← Finset.mul_sum]; ring
    rw [hadd, ha, hb, hm]
    ring
  linarith

private lemma one_mem_admissible : (1 : ℝ) ∈ admissibleConstants := by
  classical
  intro ε hε
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn x hx hx_pos => ?_⟩
  let incSets : Fin n → Finset (Finset (Fin n)) := fun i =>
    Finset.univ.filter (fun I => i ∈ I ∧ (∀ k ∈ I, k ≤ i) ∧ MonotoneOn x ↑I)
  let decSets : Fin n → Finset (Finset (Fin n)) := fun i =>
    Finset.univ.filter (fun I => i ∈ I ∧ (∀ k ∈ I, k ≤ i) ∧ AntitoneOn x ↑I)
  have hinc_self : ∀ i, {i} ∈ incSets i := by
    intro i
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i, ?_, ?_⟩
    · intro k hk; rw [Finset.mem_singleton.mp hk]
    · intro u hu v hv _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
      subst hu; subst hv; exact le_rfl
  have hdec_self : ∀ i, {i} ∈ decSets i := by
    intro i
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i, ?_, ?_⟩
    · intro k hk; rw [Finset.mem_singleton.mp hk]
    · intro u hu v hv _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
      subst hu; subst hv; exact le_rfl
  let incSums : Fin n → Finset ℝ := fun i => (incSets i).image (fun I => ∑ k ∈ I, x k)
  let decSums : Fin n → Finset ℝ := fun i => (decSets i).image (fun I => ∑ k ∈ I, x k)
  have hinc_ne : ∀ i, (incSums i).Nonempty := fun i =>
    ⟨_, Finset.mem_image_of_mem _ (hinc_self i)⟩
  have hdec_ne : ∀ i, (decSums i).Nonempty := fun i =>
    ⟨_, Finset.mem_image_of_mem _ (hdec_self i)⟩
  let a : Fin n → ℝ := fun i => (incSums i).max' (hinc_ne i)
  let b : Fin n → ℝ := fun i => (decSums i).max' (hdec_ne i)
  have ha_mem : ∀ i, a i ∈ monotonicSubsequenceSums x := by
    intro i
    rcases Finset.mem_image.mp (Finset.max'_mem _ (hinc_ne i)) with ⟨I, hI, hsum⟩
    exact ⟨I, Or.inl (Finset.mem_filter.mp hI).2.2.2, hsum⟩
  have hb_mem : ∀ i, b i ∈ monotonicSubsequenceSums x := by
    intro i
    rcases Finset.mem_image.mp (Finset.max'_mem _ (hdec_ne i)) with ⟨I, hI, hsum⟩
    exact ⟨I, Or.inr (Finset.mem_filter.mp hI).2.2.2, hsum⟩
  have hxa : ∀ i, x i ≤ a i := fun i => by
    have hmem : x i ∈ incSums i := by
      refine Finset.mem_image.mpr ⟨{i}, hinc_self i, ?_⟩
      simp
    exact Finset.le_max' _ _ hmem
  have hxb : ∀ i, x i ≤ b i := fun i => by
    have hmem : x i ∈ decSums i := by
      refine Finset.mem_image.mpr ⟨{i}, hdec_self i, ?_⟩
      simp
    exact Finset.le_max' _ _ hmem
  let allSums : Finset ℝ := Finset.univ.image a ∪ Finset.univ.image b
  have hall_ne : allSums.Nonempty :=
    ⟨a ⟨0, hn⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let M : ℝ := allSums.max' hall_ne
  have hM_mem : M ∈ monotonicSubsequenceSums x := by
    rcases Finset.mem_union.mp (Finset.max'_mem _ hall_ne) with hm | hm
    · rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
      rw [show M = a i from hi.symm]
      exact ha_mem i
    · rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
      rw [show M = b i from hi.symm]
      exact hb_mem i
  have haM : ∀ i, a i ≤ M := fun i =>
    Finset.le_max' _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hbM : ∀ i, b i ≤ M := fun i =>
    Finset.le_max' _ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hM_nonneg : 0 ≤ M := le_trans (hx_pos ⟨0, hn⟩).le (le_trans (hxa ⟨0, hn⟩) (haM ⟨0, hn⟩))
  have hstep_inc : ∀ i j : Fin n, i < j → x i < x j → a i ≤ a j - x j := by
    intro i j hij hxij
    rcases Finset.mem_image.mp (Finset.max'_mem _ (hinc_ne i)) with ⟨I, hI, hsum⟩
    rcases Finset.mem_filter.mp hI with ⟨_, hiI, hle, hmon⟩
    have hjI : j ∉ I := fun hj => absurd (hle j hj) (not_le.mpr hij)
    have hI' : insert j I ∈ incSets j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j I, ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hkI
        · exact le_rfl
        · exact le_trans (hle k hkI) hij.le
      · intro u hu v hv huv
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
        rcases hu with rfl | huI <;> rcases hv with rfl | hvI
        · exact le_rfl
        · exact absurd (le_trans huv (hle v hvI)) (not_le.mpr hij)
        · exact le_trans (hmon huI hiI (hle u huI)) hxij.le
        · exact hmon huI hvI huv
    have hsum' : x j + a i = ∑ k ∈ insert j I, x k := by
      rw [Finset.sum_insert hjI, hsum]
    have hle' : ∑ k ∈ insert j I, x k ≤ a j :=
      Finset.le_max' (incSums j) _ (Finset.mem_image_of_mem (fun K => ∑ k ∈ K, x k) hI')
    linarith
  have hstep_dec : ∀ i j : Fin n, i < j → x j < x i → b i ≤ b j - x j := by
    intro i j hij hxji
    rcases Finset.mem_image.mp (Finset.max'_mem _ (hdec_ne i)) with ⟨I, hI, hsum⟩
    rcases Finset.mem_filter.mp hI with ⟨_, hiI, hle, hant⟩
    have hjI : j ∉ I := fun hj => absurd (hle j hj) (not_le.mpr hij)
    have hI' : insert j I ∈ decSets j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j I, ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hkI
        · exact le_rfl
        · exact le_trans (hle k hkI) hij.le
      · intro u hu v hv huv
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
        rcases hu with rfl | huI <;> rcases hv with rfl | hvI
        · exact le_rfl
        · exact absurd (le_trans huv (hle v hvI)) (not_le.mpr hij)
        · exact le_trans hxji.le (hant huI hiI (hle u huI))
        · exact hant huI hvI huv
    have hsum' : x j + b i = ∑ k ∈ insert j I, x k := by
      rw [Finset.sum_insert hjI, hsum]
    have hle' : ∑ k ∈ insert j I, x k ≤ b j :=
      Finset.le_max' (decSums j) _ (Finset.mem_image_of_mem (fun K => ∑ k ∈ K, x k) hI')
    linarith
  have hdisj_lt : ∀ i j : Fin n, i < j →
      Disjoint (Set.Ioc (a i - x i) (a i)) (Set.Ioc (a j - x j) (a j)) ∨
      Disjoint (Set.Ioc (b i - x i) (b i)) (Set.Ioc (b j - x j) (b j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne (hx.ne hij.ne) with hlt | hgt
    · left
      have hle := hstep_inc i j hij hlt
      exact Set.disjoint_left.mpr (fun t ht1 ht2 => by linarith [ht1.2, ht2.1])
    · right
      have hle := hstep_dec i j hij hgt
      exact Set.disjoint_left.mpr (fun t ht1 ht2 => by linarith [ht1.2, ht2.1])
  have hdisj : ∀ i j : Fin n, i ≠ j →
      Disjoint (Set.Ioc (a i - x i) (a i)) (Set.Ioc (a j - x j) (a j)) ∨
      Disjoint (Set.Ioc (b i - x i) (b i)) (Set.Ioc (b j - x j) (b j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hdisj_lt i j hlt
    · exact (hdisj_lt j i hgt).imp (fun h => h.symm) (fun h => h.symm)
  have harea := sum_mul_le_of_disjoint_Ioc (fun i => a i - x i) a (fun i => b i - x i) b M
    hM_nonneg (fun i => sub_nonneg.mpr (hxa i)) (fun i => sub_le_self _ (hx_pos i).le) haM
    (fun i => sub_nonneg.mpr (hxb i)) (fun i => sub_le_self _ (hx_pos i).le) hbM hdisj
  have hsum_sq : ∑ i : Fin n, x i ^ 2 ≤ M * M := by
    have heq : ∑ i : Fin n, (a i - (a i - x i)) * (b i - (b i - x i)) = ∑ i : Fin n, x i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin n)) x
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hsq_bound : (∑ i : Fin n, x i) ^ 2 ≤ (Real.sqrt (n : ℝ) * M) ^ 2 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (∑ i : Fin n, x i) ^ 2
        ≤ (n : ℝ) * ∑ i : Fin n, x i ^ 2 := hcs
      _ ≤ (n : ℝ) * (M * M) := mul_le_mul_of_nonneg_left hsum_sq hn0
      _ = (Real.sqrt (n : ℝ) * M) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn0]
          ring
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, x i :=
    Finset.sum_nonneg (fun i _ => (hx_pos i).le)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hlin : ∑ i : Fin n, x i ≤ Real.sqrt (n : ℝ) * M := by
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_nonneg hsqrt_nonneg hM_nonneg]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hconst_le : 1 - ε ≤ 1 := by linarith
  refine ⟨M, hM_mem, ?_⟩
  calc (1 - ε) / Real.sqrt (n : ℝ) * (∑ i, x i)
      ≤ 1 / Real.sqrt (n : ℝ) * (∑ i, x i) := by
        apply mul_le_mul_of_nonneg_right _ hsum_nonneg
        exact div_le_div_of_nonneg_right hconst_le hsqrt_nonneg
    _ ≤ M := by
        rw [one_div, inv_mul_le_iff₀ hsqrt_pos]
        exact hlin

private lemma one_mem_upperBounds : (1 : ℝ) ∈ upperBounds admissibleConstants := by
  intro c hc
  by_contra hlt
  push_neg at hlt
  set ε : ℝ := (c - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hc ε hε)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  let k : ℕ := max N (max K 1)
  have hk_N : N ≤ k := le_max_left _ _
  have hk_K : K ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hk_eps : 1 < (k : ℝ) * ε := by
    have hK_le : (K : ℝ) ≤ k := Nat.cast_le.mpr hk_K
    have h1 : 1 / ε < (k : ℝ) := lt_of_lt_of_le hK hK_le
    exact (div_lt_iff₀ hε).mp h1
  have hn_ge : N ≤ k ^ 2 := by
    have hk_le_sq : k ≤ k ^ 2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_right k hk_pos
    exact le_trans hk_N hk_le_sq
  let pos : Fin (k ^ 2) → ℕ := fun i => (k - 1 - i.val / k) * k + i.val % k
  have hdiv_lt : ∀ i : Fin (k ^ 2), i.val / k < k := fun i =>
    Nat.div_lt_of_lt_mul (by simpa [sq] using i.isLt)
  have hpos_order : ∀ i j : Fin (k ^ 2), i < j →
      (i.val / k = j.val / k ∧ pos i < pos j) ∨ (i.val / k < j.val / k ∧ pos j < pos i) := by
    intro i j hij
    have hqi := hdiv_lt i
    have hqj := hdiv_lt j
    have hri := Nat.mod_lt i.val hk_pos
    have hrj := Nat.mod_lt j.val hk_pos
    have hi_eq : k * (i.val / k) + i.val % k = i.val := Nat.div_add_mod i.val k
    have hj_eq : k * (j.val / k) + j.val % k = j.val := Nat.div_add_mod j.val k
    have hij_val : i.val < j.val := hij
    have hq_le : i.val / k ≤ j.val / k := Nat.div_le_div_right hij_val.le
    rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
    · left
      refine ⟨hq_eq, ?_⟩
      change (k - 1 - i.val / k) * k + i.val % k < (k - 1 - j.val / k) * k + j.val % k
      have hmod_lt : i.val % k < j.val % k := by
        rw [← hi_eq, ← hj_eq, hq_eq] at hij_val
        omega
      rw [hq_eq]
      exact Nat.add_lt_add_left hmod_lt _
    · right
      refine ⟨hq_lt, ?_⟩
      change (k - 1 - j.val / k) * k + j.val % k < (k - 1 - i.val / k) * k + i.val % k
      have hsub : k - 1 - j.val / k + 1 ≤ k - 1 - i.val / k := by omega
      have hmul : (k - 1 - j.val / k + 1) * k ≤ (k - 1 - i.val / k) * k :=
        Nat.mul_le_mul_right k hsub
      rw [add_mul, one_mul] at hmul
      omega
  let δ : ℝ := 1 / (k : ℝ) ^ 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let x : Fin (k ^ 2) → ℝ := fun i => 1 + δ * (pos i : ℝ)
  have hx_inj : Function.Injective x := by
    intro i j hij
    by_contra hne
    have hpos_eq : pos i = pos j := by
      have h1 : δ * (pos i : ℝ) = δ * (pos j : ℝ) := by dsimp [x] at hij; linarith
      exact Nat.cast_injective (mul_left_cancel₀ hδ.ne' h1)
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · rcases hpos_order i j hlt' with ⟨_, hp⟩ | ⟨_, hp⟩ <;> omega
    · rcases hpos_order j i hgt' with ⟨_, hp⟩ | ⟨_, hp⟩ <;> omega
  have hx_pos : ∀ i, 0 < x i := fun i => by
    dsimp [x, δ]
    positivity
  have hx_le : ∀ i, x i ≤ 1 + 1 / (k : ℝ) := fun i => by
    dsimp [x, δ]
    have h1 : k - 1 - i.val / k + 1 ≤ k := by
      have hle : k - 1 - i.val / k ≤ k - 1 := Nat.sub_le _ _
      calc k - 1 - i.val / k + 1
          ≤ k - 1 + 1 := Nat.add_le_add_right hle 1
        _ = k := Nat.sub_add_cancel hk_pos
    have h2 : i.val % k < k := Nat.mod_lt i.val hk_pos
    have hpos_lt : pos i < k ^ 2 := by
      change (k - 1 - i.val / k) * k + i.val % k < k ^ 2
      have hmul : (k - 1 - i.val / k + 1) * k ≤ k ^ 2 := by
        calc (k - 1 - i.val / k + 1) * k
            ≤ k * k := Nat.mul_le_mul_right k h1
          _ = k ^ 2 := (sq k).symm
      rw [add_mul, one_mul] at hmul
      exact lt_of_lt_of_le (Nat.add_lt_add_left h2 _) hmul
    have hpos_real : (pos i : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hpos_lt.le
    have hmul : 1 / (k : ℝ) ^ 3 * (pos i : ℝ) ≤ 1 / (k : ℝ) ^ 3 * (k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hpos_real (by positivity)
    have hsimp : 1 / (k : ℝ) ^ 3 * (k : ℝ) ^ 2 = 1 / (k : ℝ) := by
      field_simp [hk_real_pos.ne']
    linarith
  obtain ⟨S, ⟨I, hI_mon, hI_sum⟩, hS_ge⟩ := hN (k ^ 2) hn_ge x hx_inj hx_pos
  have hI_card : I.card ≤ k := by
    rcases hI_mon with hmon | hant
    · let f : Fin (k ^ 2) → Fin k := fun i => ⟨i.val % k, Nat.mod_lt i.val hk_pos⟩
      have hinj : Set.InjOn f ↑I := by
        intro i hi j hj hfeq
        by_contra hne
        have hmod : i.val % k = j.val % k := congrArg Fin.val hfeq
        have hcontra : ∀ a ∈ I, ∀ b ∈ I, a < b → a.val % k = b.val % k → False := by
          intro a ha b hb hab hmod'
          have hdiv : a.val / k ≠ b.val / k := fun hdiv' => by
            have ha_eq : k * (a.val / k) + a.val % k = a.val := Nat.div_add_mod a.val k
            have hb_eq : k * (b.val / k) + b.val % k = b.val := Nat.div_add_mod b.val k
            exact hab.ne (Fin.ext (by rw [← ha_eq, ← hb_eq, hdiv', hmod']))
          rcases hpos_order a b hab with ⟨heq, _⟩ | ⟨_, hpos_gt⟩
          · exact hdiv heq
          · have hx_lt : x b < x a := by
              dsimp [x]
              have hp : (pos b : ℝ) < (pos a : ℝ) := Nat.cast_lt.mpr hpos_gt
              linarith [mul_lt_mul_of_pos_left hp hδ]
            have hx_le' : x a ≤ x b := hmon ha hb hab.le
            linarith
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · exact hcontra i hi j hj hlt' hmod
        · exact hcontra j hj i hi hgt' hmod.symm
      calc I.card = (I.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := Fintype.card_fin k
    · let g : Fin (k ^ 2) → Fin k := fun i => ⟨i.val / k, hdiv_lt i⟩
      have hinj : Set.InjOn g ↑I := by
        intro i hi j hj hgeq
        by_contra hne
        have hdiv : i.val / k = j.val / k := congrArg Fin.val hgeq
        have hcontra : ∀ a ∈ I, ∀ b ∈ I, a < b → a.val / k = b.val / k → False := by
          intro a ha b hb hab hdiv'
          rcases hpos_order a b hab with ⟨_, hpos_lt⟩ | ⟨hlt', _⟩
          · have hx_lt : x a < x b := by
              dsimp [x]
              have hp : (pos a : ℝ) < (pos b : ℝ) := Nat.cast_lt.mpr hpos_lt
              linarith [mul_lt_mul_of_pos_left hp hδ]
            have hx_le' : x b ≤ x a := hant ha hb hab.le
            linarith
          · exact hlt'.ne hdiv'
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · exact hcontra i hi j hj hlt' hdiv
        · exact hcontra j hj i hi hgt' hdiv.symm
      calc I.card = (I.image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := Fintype.card_fin k
  have hS_le : S ≤ (k : ℝ) + 1 := by
    rw [← hI_sum]
    calc ∑ i ∈ I, x i
        ≤ ∑ _i ∈ I, (1 + 1 / (k : ℝ)) := Finset.sum_le_sum (fun i _ => hx_le i)
      _ = (I.card : ℝ) * (1 + 1 / (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (1 + 1 / (k : ℝ)) := by
          apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI_card) (by positivity)
      _ = (k : ℝ) + 1 := by field_simp [hk_real_pos.ne']; all_goals ring
  have hsum_ge : ((k ^ 2 : ℕ) : ℝ) ≤ ∑ i : Fin (k ^ 2), x i := by
    have h1 : ∀ i : Fin (k ^ 2), (1 : ℝ) ≤ x i := fun i => by
      dsimp [x]
      have : (0 : ℝ) ≤ δ * (pos i : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg _)
      linarith
    have hcard : ((k ^ 2 : ℕ) : ℝ) = ∑ _i : Fin (k ^ 2), (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hcard]
    exact Finset.sum_le_sum (fun i _ => h1 i)
  have hsqrt : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) := by
    push_cast
    exact Real.sqrt_sq hk_real_pos.le
  have hS_lb : (k : ℝ) + (k : ℝ) * ε ≤ S := by
    have hce : c - ε = 1 + ε := by dsimp [ε]; ring
    have hnonneg : 0 ≤ (c - ε) / Real.sqrt ((k ^ 2 : ℕ) : ℝ) := by
      rw [hce, hsqrt]
      positivity
    have h1 : (c - ε) / Real.sqrt ((k ^ 2 : ℕ) : ℝ) * ((k ^ 2 : ℕ) : ℝ) ≤ S :=
      le_trans (mul_le_mul_of_nonneg_left hsum_ge hnonneg) hS_ge
    rw [hce, hsqrt] at h1
    have h2 : (1 + ε) / (k : ℝ) * ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) + (k : ℝ) * ε := by
      push_cast
      field_simp [hk_real_pos.ne']
      all_goals ring
    linarith
  linarith

theorem solution : type_of% @Erdos1026.erdos_1026 := by
  exact ⟨one_mem_admissible, one_mem_upperBounds⟩

end Submission
