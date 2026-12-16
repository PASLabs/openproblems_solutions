import FormalConjectures.Arxiv.«0805.3777».TensorRank
namespace Submission
open Arxiv.«0805.3777»
theorem rk {ds : List ℕ} (T : Holor ℂ ds) : Holor.CPRankMax T.cprank T := by
  classical
  unfold Holor.cprank
  exact Nat.find_spec (p := fun n => Holor.CPRankMax n T)
    ⟨ds.prod, Holor.cprankMax_upper_bound T⟩
theorem solution : type_of% @Arxiv.«0805.3777».isMaxRank_le_two_mul_isGenericRank := by
  intro ds r R hr hR
  obtain ⟨U, hU, hUd, hUr⟩ := hr
  obtain ⟨T, hT⟩ := hR.1
  haveI : IsTopologicalAddGroup (Holor ℂ ds) :=
    inferInstanceAs (IsTopologicalAddGroup (HolorIndex ds → ℂ))
  have hV : IsOpen (Set.preimage (fun x => T - x) U) := hU.preimage (continuous_const.sub continuous_id)
  obtain ⟨u, hu⟩ := hUd.nonempty
  obtain ⟨a, ha, hb⟩ := hUd.inter_open_nonempty _ hV ⟨T - u, by simpa using hu⟩
  have h := Holor.cprankMax_add (rk a) (rk (T - a))
  rw [hUr a hb, hUr _ ha, add_sub_cancel] at h
  rw [← hT, two_mul]
  classical
  show Holor.cprank T ≤ _
  unfold Holor.cprank
  exact Nat.find_min' _ h
end Submission
