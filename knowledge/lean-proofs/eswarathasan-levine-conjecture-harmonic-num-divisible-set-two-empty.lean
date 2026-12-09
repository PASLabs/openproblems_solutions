import FormalConjectures.Wikipedia.EswarathasanLevineConjecture
namespace Submission

theorem solution : type_of% @EswarathasanLevineConjecture.harmonicNumDivisibleSet_two_empty := by
  ext n
  simp only [EswarathasanLevineConjecture.harmonicNumDivisibleSet, Set.mem_setOf_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hn hdvd
  have h := padicValRat_two_harmonic n
  have hpos : 0 < harmonic n := harmonic_pos (by omega)
  have hnum : (harmonic n).num ≠ 0 := Rat.num_ne_zero.2 hpos.ne'
  have h2 : 2 ∣ (harmonic n).num.natAbs := Int.ofNat_dvd_left.1 hdvd
  have hden : ¬ 2 ∣ (harmonic n).den := by
    intro hd
    have := Nat.dvd_gcd h2 hd
    rw [(harmonic n).reduced] at this
    norm_num at this
  have hv1 : padicValNat 2 (harmonic n).den = 0 := padicValNat.eq_zero_of_not_dvd hden
  have hv2 : 1 ≤ padicValNat 2 (harmonic n).num.natAbs :=
    one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 hnum) h2
  unfold padicValRat padicValInt at h
  omega
end Submission
