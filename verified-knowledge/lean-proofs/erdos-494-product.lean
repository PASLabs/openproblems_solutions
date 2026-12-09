import FormalConjectures.ErdosProblems.«494»

namespace Submission

theorem solution : type_of% @Erdos494.erdos_494.variants.product := by
  classical
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 :=
    ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have h1 : ω ≠ 1 := hω.ne_one (by norm_num)
  have h0 : ω ≠ 0 := by
    rintro h
    rw [h] at h3
    norm_num at h3
  let e : ℂ ↪ ℂ := ⟨fun x => ω * x, mul_right_injective₀ h0⟩
  let A : Finset ℂ := {1, 2, 3, 4}
  have hA : A.card = 4 := by
    simp only [A]
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  refine ⟨A, A.map e, by omega, by rw [Finset.card_map], by simp [A], ?_, ?_, ?_⟩
  · rw [Finset.mem_map]
    rintro ⟨a, ha, hae⟩
    have : ω * a = 0 := hae
    rcases mul_eq_zero.1 this with h | h
    · exact h0 h
    · subst h
      simp [A] at ha
  · unfold Erdos494.prodMultiset
    rw [Finset.powersetCard_map]
    simp only [Finset.map_val, Multiset.map_map]
    symm
    apply Multiset.map_congr rfl
    intro s hs
    have hs' : s ∈ Finset.powersetCard 3 A := hs
    have hs3 : s.card = 3 := (Finset.mem_powersetCard.1 hs').2
    have hm : (Finset.mapEmbedding e).toEmbedding s = s.map e := Finset.mapEmbedding_apply
    simp only [Function.comp_apply, hm, Finset.prod_map, id]
    simp only [e, Function.Embedding.coeFn_mk]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hs3, h3, one_mul]
  · intro h
    have hmem : ω ∈ A.map e := Finset.mem_map.2 ⟨1, by simp [A], by simp [e]⟩
    rw [← h] at hmem
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h' | h' | h' | h'
    · exact h1 h'
    all_goals
      rw [h'] at h3
      norm_num at h3

end Submission
