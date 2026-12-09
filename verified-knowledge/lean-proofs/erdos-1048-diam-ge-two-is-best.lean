import FormalConjectures.ErdosProblems.«1048»

namespace Submission

open Polynomial

theorem solution : type_of% @Erdos1048.erdos_1048.variants.diam_ge_two_is_best := by
  intro n hn
  have hset : Erdos1043.levelSet ((X : ℂ[X]) ^ n) = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [Erdos1043.levelSet, Set.mem_setOf_eq, eval_pow, eval_X, norm_pow,
      Metric.mem_closedBall, dist_zero_right]
    exact pow_le_one_iff_of_nonneg (norm_nonneg z) (by omega)
  rw [hset, (convex_closedBall (0 : ℂ) 1).isPreconnected.connectedComponentIn
    (Metric.mem_closedBall_self zero_le_one)]
  apply le_antisymm
  · apply Metric.ediam_le
    intro x hx y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    rw [edist_dist]
    have : dist x y ≤ 2 := by
      rw [dist_eq_norm]
      linarith [norm_sub_le x y]
    calc ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal this
      _ = 2 := by simp
  · have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have h2 : (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have := Metric.edist_le_ediam_of_mem h1 h2
    refine le_trans (le_of_eq ?_) this
    rw [edist_dist, dist_eq_norm]
    norm_num

end Submission
