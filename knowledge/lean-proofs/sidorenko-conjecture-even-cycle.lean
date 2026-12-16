import FormalConjectures.Wikipedia.SidorenkoConjecture
namespace Submission

open Finset SimpleGraph

private lemma cycleGraph_adj_iff (m : ℕ) (hm : 3 ≤ m) (i j : Fin m) :
    (cycleGraph m).Adj i j ↔ j.val = (i.val + 1) % m ∨ i.val = (j.val + 1) % m := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨r, rfl⟩
  have h1val : (1 : Fin (r + 3)).val = 1 := by
    simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < r + 3)]
  have hsub : ∀ x y : Fin (r + 3), (x - y = 1 ↔ x.val = (y.val + 1) % (r + 3)) := by
    intro x y
    rw [sub_eq_iff_eq_add, add_comm 1 y, Fin.ext_iff, Fin.val_add, h1val]
  change (i - j = 1 ∨ j - i = 1) ↔ _
  rw [hsub i j, hsub j i, or_comm]

private lemma card_edgeFinset_cycleGraph (m : ℕ) (hm : 3 ≤ m) :
    (cycleGraph m).edgeFinset.card = m := by
  haveI : NeZero m := ⟨by omega⟩
  have h1val : (1 : Fin m).val = 1 := by
    simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hdeg : ∀ i : Fin m, (cycleGraph m).degree i = 2 := by
    intro i
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    have hset : Finset.univ.filter (fun j => (cycleGraph m).Adj i j) = {i + 1, i - 1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, cycleGraph_adj_iff m hm]
      have h1 : j = i + 1 ↔ j.val = (i.val + 1) % m := by
        rw [Fin.ext_iff, Fin.val_add, h1val]
      have h2 : j = i - 1 ↔ i.val = (j.val + 1) % m := by
        rw [eq_sub_iff_add_eq, Fin.ext_iff, Fin.val_add, h1val]
        exact eq_comm
      rw [h1, h2]
    rw [hset]
    have hne : i + 1 ≠ i - 1 := by
      intro h
      have h11 : i + (1 + 1) = i := by
        calc i + (1 + 1) = (i + 1) + 1 := (add_assoc i 1 1).symm
          _ = (i - 1) + 1 := by rw [h]
          _ = i := sub_add_cancel i 1
      have h11_zero : i + (1 + 1) = i + 0 := by rw [add_zero]; exact h11
      have hzero : (1 : Fin m) + 1 = 0 := add_left_cancel h11_zero
      have hval := congrArg Fin.val hzero
      simp [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : 2 < m)] at hval
    exact Finset.card_pair hne
  have hsum := (cycleGraph m).sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl (fun i _ => hdeg i)] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private def adjMatrixNat {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj] :
    Matrix W W ℕ :=
  Matrix.of (fun u v => if G.Adj u v then 1 else 0)

private lemma matrix_pow_apply_eq_card_walks {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (r : ℕ) (u v : W) :
    (adjMatrixNat G ^ r) u v =
      Fintype.card {w : Fin (r + 1) → W //
        w 0 = u ∧ w (Fin.last r) = v ∧ ∀ i : Fin r, G.Adj (w i.castSucc) (w i.succ)} := by
  induction r generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · rw [if_pos huv]
      symm
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨fun _ => u, rfl, huv, fun i => Fin.elim0 i⟩, ?_⟩
      rintro ⟨w, hw0, _, _⟩
      ext i
      obtain rfl := Fin.fin_one_eq_zero i
      exact hw0
    · rw [if_neg huv]
      symm
      haveI : IsEmpty {w : Fin 1 → W //
          w 0 = u ∧ w (Fin.last 0) = v ∧ ∀ i : Fin 0, G.Adj (w i.castSucc) (w i.succ)} :=
        ⟨fun w => huv (w.2.1.symm.trans w.2.2.1)⟩
      exact Fintype.card_eq_zero
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    have hsum : ∑ x : W,
        Fintype.card {w : Fin (r + 1) → W //
          w 0 = u ∧ w (Fin.last r) = x ∧ ∀ i : Fin r, G.Adj (w i.castSucc) (w i.succ)} *
          adjMatrixNat G x v =
        Fintype.card (Σ x : W,
          {p : {w : Fin (r + 1) → W //
            w 0 = u ∧ w (Fin.last r) = x ∧ ∀ i : Fin r, G.Adj (w i.castSucc) (w i.succ)} //
            G.Adj x v}) := by
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro x _
      dsimp [adjMatrixNat]
      by_cases hx : G.Adj x v
      · rw [if_pos hx, mul_one]
        exact (Fintype.card_congr
          { toFun := fun p => p.1
            invFun := fun w => ⟨w, hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }).symm
      · rw [if_neg hx, mul_zero]
        haveI : IsEmpty {p : {w : Fin (r + 1) → W //
            w 0 = u ∧ w (Fin.last r) = x ∧ ∀ i : Fin r, G.Adj (w i.castSucc) (w i.succ)} //
            G.Adj x v} := ⟨fun p => hx p.2⟩
        exact Fintype.card_eq_zero.symm
    rw [hsum]
    refine Fintype.card_congr ?_
    have hsigma : ∀ {a b : W} {f g : Fin (r + 1) → W}
        (_ : a = b) (_ : f = g)
        (hf : f 0 = u ∧ f (Fin.last r) = a ∧ ∀ i : Fin r, G.Adj (f i.castSucc) (f i.succ))
        (hg : g 0 = u ∧ g (Fin.last r) = b ∧ ∀ i : Fin r, G.Adj (g i.castSucc) (g i.succ))
        (haf : G.Adj a v) (hbg : G.Adj b v),
        (⟨a, ⟨⟨f, hf⟩, haf⟩⟩ : Σ x : W, {p : {w : Fin (r + 1) → W //
            w 0 = u ∧ w (Fin.last r) = x ∧ ∀ i : Fin r, G.Adj (w i.castSucc) (w i.succ)} //
            G.Adj x v}) = ⟨b, ⟨⟨g, hg⟩, hbg⟩⟩ := by
      rintro a _ f _ rfl rfl hf hg haf hbg
      rfl
    refine
      { toFun := fun ⟨x, ⟨⟨w, hw0, hwr, hwadj⟩, hx⟩⟩ =>
          ⟨Fin.snoc w v,
            by rw [show (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc from rfl,
                   Fin.snoc_castSucc]; exact hw0,
            by simp [Fin.snoc_last],
            fun i => Fin.lastCases
              (by rw [Fin.snoc_castSucc, show (Fin.last r).succ = Fin.last (r + 1) from rfl,
                      Fin.snoc_last, hwr]
                  exact hx)
              (fun j => by
                rw [Fin.snoc_castSucc, show j.castSucc.succ = j.succ.castSucc from rfl,
                    Fin.snoc_castSucc]
                exact hwadj j)
              i⟩
        invFun := fun ⟨w, hw0, hwr, hwadj⟩ =>
          ⟨w (Fin.last r).castSucc,
            ⟨⟨fun i => w i.castSucc, hw0, rfl, fun i => hwadj i.castSucc⟩,
              by rw [← hwr]; exact hwadj (Fin.last r)⟩⟩
        left_inv := fun ⟨x, ⟨⟨w, hw0, hwr, hwadj⟩, hx⟩⟩ => by
          subst hwr
          refine hsigma ?_ ?_ _ _ _ _
          · simp [Fin.snoc_castSucc]
          · ext i; simp [Fin.snoc_castSucc]
        right_inv := fun ⟨w, hw0, hwr, hwadj⟩ => by
          ext j
          dsimp only
          by_cases hj : j = Fin.last (r + 1)
          · rw [hj, Fin.snoc_last]; exact hwr.symm
          · have hlt : j.val < r + 1 :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h))
            have hi : j = (⟨j.val, hlt⟩ : Fin (r + 1)).castSucc := Fin.ext rfl
            rw [hi, Fin.snoc_castSucc] }

private lemma homCount_cycleGraph_eq_trace {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (m : ℕ) (hm : 3 ≤ m) :
    homCount (cycleGraph m) G = (adjMatrixNat G ^ m).trace := by
  haveI : NeZero m := ⟨by omega⟩
  have h1val : (1 : Fin m).val = 1 := by
    simp [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < m)]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, matrix_pow_apply_eq_card_walks]
  rw [← Fintype.card_sigma]
  unfold homCount
  have hsnoc_succ : ∀ (f : Fin m → W) (i : Fin m),
      (Fin.snoc f (f 0) : Fin (m + 1) → W) i.succ = f (i + 1) := by
    intro f i
    by_cases hi : i.val + 1 < m
    · have h1 : i.succ = (i + 1).castSucc := by
        ext
        simp [Fin.val_add, h1val, Nat.mod_eq_of_lt hi]
      rw [h1, Fin.snoc_castSucc]
    · have him : i.val + 1 = m := by omega
      have h1 : i.succ = Fin.last m := by ext; exact him
      have h2 : i + 1 = 0 := by
        ext
        simp [Fin.val_add, h1val, him]
      rw [h1, h2, Fin.snoc_last]
  have hw_next : ∀ (w : Fin (m + 1) → W),
      w 0 = w (Fin.last m) →
      (∀ i : Fin m, G.Adj (w i.castSucc) (w i.succ)) →
      ∀ i : Fin m, G.Adj (w i.castSucc) (w (i + 1).castSucc) := by
    intro w h0m hwadj i
    by_cases hi : i.val + 1 < m
    · have h1 : (i + 1).castSucc = i.succ := by
        ext
        simp [Fin.val_add, h1val, Nat.mod_eq_of_lt hi]
      rw [h1]
      exact hwadj i
    · have him : i.val + 1 = m := by omega
      have h1 : i + 1 = 0 := by
        ext
        simp [Fin.val_add, h1val, him]
      have h2 : i.succ = Fin.last m := by ext; exact him
      rw [h1, show (0 : Fin m).castSucc = 0 from Fin.ext (by simp), h0m, ← h2]
      exact hwadj i
  have hsigma : ∀ {u₁ u₂ : W} {w₁ w₂ : Fin (m + 1) → W}
      (_ : u₁ = u₂) (_ : w₁ = w₂)
      (h1 : w₁ 0 = u₁ ∧ w₁ (Fin.last m) = u₁ ∧ ∀ i : Fin m, G.Adj (w₁ i.castSucc) (w₁ i.succ))
      (h2 : w₂ 0 = u₂ ∧ w₂ (Fin.last m) = u₂ ∧ ∀ i : Fin m, G.Adj (w₂ i.castSucc) (w₂ i.succ)),
      (⟨u₁, ⟨w₁, h1⟩⟩ : Σ u : W, {w : Fin (m + 1) → W //
          w 0 = u ∧ w (Fin.last m) = u ∧ ∀ i : Fin m, G.Adj (w i.castSucc) (w i.succ)}) =
      ⟨u₂, ⟨w₂, h2⟩⟩ := by
    rintro u₁ _ w₁ _ rfl rfl h1 h2
    rfl
  refine Fintype.card_congr ?_
  refine
    { toFun := fun f =>
        ⟨f 0, ⟨Fin.snoc (f : Fin m → W) (f 0),
          by rw [show (0 : Fin (m + 1)) = (0 : Fin m).castSucc from Fin.ext (by simp),
                 Fin.snoc_castSucc],
          by simp [Fin.snoc_last],
          fun i => by
            rw [Fin.snoc_castSucc, hsnoc_succ]
            exact f.map_adj ((cycleGraph_adj_iff m hm i (i + 1)).mpr
              (Or.inl (by simp [Fin.val_add, h1val])))⟩⟩
      invFun := fun ⟨u, ⟨w, hw0, hwm, hwadj⟩⟩ =>
        { toFun := fun i => w i.castSucc
          map_rel' := fun {a b} hab => by
            have hadj := hw_next w (hw0.trans hwm.symm) hwadj
            rcases (cycleGraph_adj_iff m hm a b).mp hab with h | h
            · have hb : b = a + 1 := Fin.ext (by simpa [Fin.val_add, h1val] using h)
              subst hb; exact hadj a
            · have ha : a = b + 1 := Fin.ext (by simpa [Fin.val_add, h1val] using h)
              subst ha; exact (hadj b).symm }
      left_inv := fun f => by
        ext i
        simp [Fin.snoc_castSucc]
      right_inv := fun ⟨u, ⟨w, hw0, hwm, hwadj⟩⟩ => by
        refine hsigma hw0 ?_ _ _
        ext j
        dsimp only
        by_cases hj : j = Fin.last m
        · rw [hj, Fin.snoc_last]
          change w (0 : Fin m).castSucc = w (Fin.last m)
          rw [show (0 : Fin m).castSucc = 0 from Fin.ext (by simp)]
          exact hw0.trans hwm.symm
        · have hlt : j.val < m :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h))
          have hi : j = (⟨j.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
          rw [hi, Fin.snoc_castSucc]; rfl }

theorem solution : type_of% @SidorenkoConjecture.sidorenko_conjecture.variants.even_cycle := by
  intro k hk W _ _ _ G _
  have hm : 3 ≤ 2 * k := by omega
  rw [card_edgeFinset_cycleGraph (2 * k) hm]
  set N : ℕ := Fintype.card W with hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
  have hLbase : homDensity (completeGraph (Fin 2)) G =
      (∑ v : W, (G.degree v : ℝ)) / (N : ℝ) ^ 2 := by
    unfold homDensity
    rw [SidorenkoConjecture.homCount_completeGraph_fin_two_eq_two_mul_card_edgeFinset,
      ← G.sum_degrees_eq_twice_card_edges]
    simp only [Fintype.card_fin, ← hN]
    push_cast
    ring
  let A : Matrix W W ℝ := Matrix.of (fun u v => if G.Adj u v then 1 else 0)
  have hA_eq : A = (Nat.castRingHom ℝ).mapMatrix (adjMatrixNat G) := by
    ext u v
    dsimp [A, adjMatrixNat]
    by_cases h : G.Adj u v <;> simp [h]
  have hR_trace : (homCount (cycleGraph (2 * k)) G : ℝ) = (A ^ (2 * k)).trace := by
    rw [homCount_cycleGraph_eq_trace G (2 * k) hm, hA_eq, ← map_pow]
    simp only [Matrix.trace, Matrix.diag_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Nat.cast_sum]
    rfl
  have hR : homDensity (cycleGraph (2 * k)) G = (A ^ (2 * k)).trace / (N : ℝ) ^ (2 * k) := by
    unfold homDensity
    rw [hR_trace, Fintype.card_fin, ← hN]
  rw [hLbase, hR]
  have hA : A.IsHermitian := by
    ext u v
    simp [A, Matrix.conjTranspose_apply, G.adj_comm]
  let U : Matrix W W ℝ := hA.eigenvectorUnitary
  let lam : W → ℝ := hA.eigenvalues
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal lam * star U := by
    have h := hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_id] at h
    exact h
  have hApow : ∀ m : ℕ, A ^ m = U * Matrix.diagonal (fun i => lam i ^ m) * star U := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one]
      exact hU2.symm
    | succ m ih =>
      rw [pow_succ, ih, hspec]
      calc (U * Matrix.diagonal (fun i => lam i ^ m) * star U) * (U * Matrix.diagonal lam * star U)
          = U * Matrix.diagonal (fun i => lam i ^ m) * (star U * U) *
              Matrix.diagonal lam * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => lam i ^ m) * 1 * Matrix.diagonal lam * star U := by
            rw [hU1]
        _ = U * (Matrix.diagonal (fun i => lam i ^ m) * Matrix.diagonal lam) * star U := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => lam i ^ (m + 1)) * star U := by
            simp only [Matrix.diagonal_mul_diagonal, pow_succ]
  have htrace : (A ^ (2 * k)).trace = ∑ i : W, lam i ^ (2 * k) := by
    rw [hApow (2 * k), Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul,
      Matrix.trace_diagonal]
  let c : W → ℝ := fun i => ∑ u : W, U u i
  have hc_sq : ∑ i : W, c i ^ 2 = (N : ℝ) := by
    calc ∑ i : W, c i ^ 2
        = ∑ i : W, (∑ u : W, U u i) * (∑ w : W, U w i) := by
          apply Finset.sum_congr rfl; intro i _; rw [sq]
      _ = ∑ u : W, ∑ w : W, ∑ i : W, U u i * U w i := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          exact Finset.sum_comm
      _ = ∑ u : W, ∑ w : W, (U * star U) u w := by
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro w _
          rw [Matrix.mul_apply]
          apply Finset.sum_congr rfl; intro i _
          simp [Matrix.star_apply]
      _ = ∑ u : W, ∑ w : W, (1 : Matrix W W ℝ) u w := by rw [hU2]
      _ = (N : ℝ) := by
          simp [Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ, ← hN]
  have hdeg_sum : ∑ u : W, (G.degree u : ℝ) = ∑ i : W, lam i * c i ^ 2 := by
    have h1 : ∑ u : W, (G.degree u : ℝ) = ∑ u : W, ∑ w : W, A u w := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro w _
      simp [A]
    have h2 : ∑ u : W, ∑ w : W, A u w = ∑ i : W, lam i * c i ^ 2 := by
      calc ∑ u : W, ∑ w : W, A u w
          = ∑ u : W, ∑ w : W, ∑ i : W, (U u i * lam i) * U w i := by
            apply Finset.sum_congr rfl; intro u _
            apply Finset.sum_congr rfl; intro w _
            rw [hspec, Matrix.mul_apply]
            apply Finset.sum_congr rfl; intro i _
            simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
        _ = ∑ i : W, ∑ u : W, ∑ w : W, lam i * (U u i * U w i) := by
            rw [Finset.sum_comm]
            have hsw : ∑ w : W, ∑ u : W, ∑ i : W, (U u i * lam i) * U w i =
                ∑ i : W, ∑ w : W, ∑ u : W, (U u i * lam i) * U w i := by
              calc ∑ w : W, ∑ u : W, ∑ i : W, (U u i * lam i) * U w i
                  = ∑ w : W, ∑ i : W, ∑ u : W, (U u i * lam i) * U w i := by
                    apply Finset.sum_congr rfl; intro w _; exact Finset.sum_comm
                _ = ∑ i : W, ∑ w : W, ∑ u : W, (U u i * lam i) * U w i := Finset.sum_comm
            rw [hsw]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro u _
            apply Finset.sum_congr rfl; intro w _
            ring
        _ = ∑ i : W, lam i * c i ^ 2 := by
            apply Finset.sum_congr rfl; intro i _
            calc ∑ u : W, ∑ w : W, lam i * (U u i * U w i)
                = ∑ u : W, lam i * (U u i * ∑ w : W, U w i) := by
                  apply Finset.sum_congr rfl; intro u _
                  simp_rw [← mul_assoc, ← Finset.mul_sum]
              _ = lam i * ((∑ u : W, U u i) * (∑ w : W, U w i)) := by
                  rw [← Finset.mul_sum, ← Finset.sum_mul]
              _ = lam i * c i ^ 2 := by rw [sq]
    exact h1.trans h2
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset W)
    (fun i => |lam i|) Finset.univ_nonempty
  set D : ℝ := ∑ v : W, (G.degree v : ℝ)
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hD_le : D ≤ |lam i₀| * (N : ℝ) := by
    calc D = ∑ i : W, lam i * c i ^ 2 := hdeg_sum
      _ ≤ ∑ i : W, |lam i| * c i ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ ∑ i : W, |lam i₀| * c i ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (sq_nonneg _)
      _ = |lam i₀| * ∑ i : W, c i ^ 2 := by rw [← Finset.mul_sum]
      _ = |lam i₀| * (N : ℝ) := by rw [hc_sq]
  have hD_div_le : D / (N : ℝ) ≤ |lam i₀| := (div_le_iff₀ hNpos).mpr hD_le
  have hpow_le : (D / (N : ℝ)) ^ (2 * k) ≤ (A ^ (2 * k)).trace := by
    have h1 : (D / (N : ℝ)) ^ (2 * k) ≤ |lam i₀| ^ (2 * k) :=
      pow_le_pow_left₀ (div_nonneg hD_nonneg hNpos.le) hD_div_le (2 * k)
    have h2 : |lam i₀| ^ (2 * k) = lam i₀ ^ (2 * k) := by
      rw [pow_mul, pow_mul, sq_abs]
    have h3 : lam i₀ ^ (2 * k) ≤ ∑ i : W, lam i ^ (2 * k) :=
      Finset.single_le_sum (f := fun i => lam i ^ (2 * k))
        (fun i _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)
        (Finset.mem_univ i₀)
    rw [htrace]
    exact h1.trans (h2 ▸ h3)
  calc (D / (N : ℝ) ^ 2) ^ (2 * k)
      = (D / (N : ℝ)) ^ (2 * k) / (N : ℝ) ^ (2 * k) := by
        rw [div_pow, div_pow, div_div, ← pow_mul, ← pow_add,
          show 2 * (2 * k) = 2 * k + 2 * k by ring]
    _ ≤ (A ^ (2 * k)).trace / (N : ℝ) ^ (2 * k) :=
        div_le_div_of_nonneg_right hpow_le (by positivity)

end Submission
