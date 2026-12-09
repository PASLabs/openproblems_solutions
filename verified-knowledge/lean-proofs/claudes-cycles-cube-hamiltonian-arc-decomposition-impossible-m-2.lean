import FormalConjectures.Paper.ClaudesCycles
namespace Submission
open ClaudesCycles

def enc (v : Vertex 2) : Fin 8 := Fin.ofNat 8 ((v 0).val + 2 * (v 1).val + 4 * (v 2).val)

def dec (i : Fin 8) : Vertex 2 :=
  ![((i.val % 2 : ℕ) : ZMod 2), ((i.val / 2 % 2 : ℕ) : ZMod 2), ((i.val / 4 % 2 : ℕ) : ZMod 2)]

theorem dec_enc : ∀ v : Vertex 2, dec (enc v) = v := by decide +kernel

def fl (b : Fin 3) (i : Fin 8) : Fin 8 := Fin.ofNat 8 (i.val ^^^ 2 ^ b.val)

theorem enc_bump : ∀ (b : Fin 3) (v : Vertex 2), enc (bumpAt b v) = fl b (enc v) := by
  decide +kernel

theorem enc_zero : ∀ v : Vertex 2, enc v = 0 → v = 0 := by decide +kernel

def T (d : Fin 8 → Fin 3) (v : Vertex 2) : Vertex 2 := bumpAt (d (enc v)) v

def S (d : Fin 8 → Fin 3) (i : Fin 8) : Fin 8 := fl (d i) i

theorem enc_iter (d : Fin 8 → Fin 3) : ∀ (k : ℕ) (v : Vertex 2), enc ((T d)^[k] v) = (S d)^[k] (enc v) := by
  intro k
  induction k with
  | zero => intro v; rfl
  | succ k ih =>
    intro v
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    simp only [T, S, enc_bump]

def Good (d : Fin 8 → Fin 3) : Prop :=
  (∀ k : Fin 7, (S d)^[k.val + 1] 0 ≠ 0) ∧ (S d)^[8] 0 = 0

instance (d : Fin 8 → Fin 3) : Decidable (Good d) := by unfold Good; infer_instance

def L : List (Fin 8 → Fin 3) := [
  ![0, 1, 1, 2, 1, 0, 2, 1],
  ![0, 1, 2, 0, 2, 0, 0, 1],
  ![0, 2, 1, 0, 1, 0, 0, 2],
  ![0, 2, 2, 0, 2, 1, 1, 2],
  ![1, 0, 0, 2, 0, 2, 1, 0],
  ![1, 0, 2, 1, 0, 1, 1, 2],
  ![1, 2, 0, 1, 2, 1, 1, 0],
  ![1, 2, 2, 1, 2, 0, 0, 2],
  ![2, 0, 0, 1, 0, 1, 2, 0],
  ![2, 0, 0, 2, 1, 2, 2, 1],
  ![2, 1, 1, 0, 1, 2, 0, 1],
  ![2, 1, 1, 2, 0, 2, 2, 0]]

theorem good0 : ∀ a1 a2 a3 a4 a5 a6 a7 : Fin 3,
    Good ![0, a1, a2, a3, a4, a5, a6, a7] → ![0, a1, a2, a3, a4, a5, a6, a7] ∈ L := by
  decide +kernel

theorem good1 : ∀ a1 a2 a3 a4 a5 a6 a7 : Fin 3,
    Good ![1, a1, a2, a3, a4, a5, a6, a7] → ![1, a1, a2, a3, a4, a5, a6, a7] ∈ L := by
  decide +kernel

theorem good2 : ∀ a1 a2 a3 a4 a5 a6 a7 : Fin 3,
    Good ![2, a1, a2, a3, a4, a5, a6, a7] → ![2, a1, a2, a3, a4, a5, a6, a7] ∈ L := by
  decide +kernel

theorem goodL : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Fin 3,
    Good ![a0, a1, a2, a3, a4, a5, a6, a7] → ![a0, a1, a2, a3, a4, a5, a6, a7] ∈ L := by
  intro a0
  fin_cases a0
  · exact good0
  · exact good1
  · exact good2

set_option maxRecDepth 4000 in
theorem tripleB : (L.all fun d0 => L.all fun d1 => L.all fun d2 =>
    (List.finRange 8).any fun i => d0 i == d1 i || (d0 i == d2 i || d1 i == d2 i)) = true := by
  decide +kernel

theorem tripleL : ∀ d0 ∈ L, ∀ d1 ∈ L, ∀ d2 ∈ L,
    ∃ i : Fin 8, d0 i = d1 i ∨ d0 i = d2 i ∨ d1 i = d2 i := by
  intro d0 h0 d1 h1 d2 h2
  have hb := tripleB
  simp only [List.all_eq_true] at hb
  obtain ⟨i, -, hi⟩ := List.any_eq_true.1 (hb d0 h0 d1 h1 d2 h2)
  exact ⟨i, by simpa only [Bool.or_eq_true, beq_iff_eq] using hi⟩

theorem solution : type_of% @ClaudesCycles.cube_hamiltonian_arc_decomposition_impossible_m2 := by
  rintro ⟨σ, hcyc, huniq⟩
  have hadj : ∀ c v, ∃ b, bumpAt b v = σ c v := fun c v => (hcyc c).1 v
  choose f hf using hadj
  let d : Fin 3 → Fin 8 → Fin 3 := fun c i => f c (dec i)
  have hT : ∀ c, ⇑(σ c) = T (d c) := by
    intro c; funext v
    simp only [T, d, dec_enc v]
    exact (hf c v).symm
  have henc0 : enc 0 = 0 := by decide
  have hgood : ∀ c, Good (d c) := by
    intro c
    have hc := (hcyc c).2.1
    have hord : orderOf (σ c) = 8 := by
      rw [hc.orderOf, (hcyc c).2.2]; rfl
    have h0 : (σ c) 0 ≠ 0 := by
      rw [← Equiv.Perm.mem_support, (hcyc c).2.2]; exact Finset.mem_univ _
    refine ⟨fun k hk => ?_, ?_⟩
    · have e := enc_iter (d c) (k.val + 1) 0
      rw [henc0, hk, ← hT, ← Equiv.Perm.coe_pow] at e
      have hk' := enc_zero _ e
      have h1 : σ c ^ (k.val + 1) = 1 := hc.pow_eq_one_iff.2 ⟨0, h0, hk'⟩
      have h2 := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at h2
      have := Nat.le_of_dvd (Nat.succ_pos _) h2
      omega
    · have h8 : σ c ^ 8 = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
      have e := enc_iter (d c) 8 0
      rw [henc0, ← hT, ← Equiv.Perm.coe_pow, h8, Equiv.Perm.one_apply, henc0] at e
      exact e.symm
  have hmem : ∀ c, d c ∈ L := by
    intro c
    have e : d c = ![d c 0, d c 1, d c 2, d c 3, d c 4, d c 5, d c 6, d c 7] := by
      funext i; fin_cases i <;> rfl
    rw [e]
    exact goodL _ _ _ _ _ _ _ _ (e ▸ hgood c)
  have hdist : ∀ c c' : Fin 3, ∀ i : Fin 8, d c i = d c' i → c = c' := by
    intro c c' i h
    obtain ⟨c0, -, hu⟩ := huniq (dec i) (d c i)
    have a := hu c (hf c (dec i)).symm
    have b := hu c' (by rw [h]; exact (hf c' (dec i)).symm)
    rw [a, b]
  obtain ⟨i, h | h | h⟩ := tripleL _ (hmem 0) _ (hmem 1) _ (hmem 2)
  · exact absurd (hdist 0 1 i h) (by decide)
  · exact absurd (hdist 0 2 i h) (by decide)
  · exact absurd (hdist 1 2 i h) (by decide)

end Submission
