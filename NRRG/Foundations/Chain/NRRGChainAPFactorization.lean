module

public import Mathlib
public import NRRG.Foundations.Chain.NRRGChainCore

/-!
# NRRG Chain: Average Precision Factorization

The factorization of Average Precision in terms of hit-order weighting and
degree-one normalized reciprocal-rank gain.

This module preserves an independent historical development of NRRG Theory.
Shared foundational declarations are imported from `NRRGChainCore`.
-/

public section

open scoped BigOperators

namespace NRRGChain.APFactorization

noncomputable section

@[expose] def H (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, powerLawWeight (hitOrder i) t

lemma H_one (n : ℕ) : H n 1 = idealReciprocalRankGain n := by
  unfold H idealReciprocalRankGain
  apply Finset.sum_congr rfl
  intro i _
  unfold powerLawWeight
  rw [neg_one_mul, Real.exp_neg, Real.exp_log (hitOrder_pos i), one_div]

theorem ap_eq_weighted_hit_order_mul_nrrgOne
    {m C K : ℕ} (r : Fin m → ℕ)
    (hC : 0 < C) (hK : 0 < K)
    (hr : ∀ i, 0 < r i) :
    averagePrecisionAt r C =
      (H (min C K) 1 / (C : ℝ)) *
      ((∑ i : Fin m, precisionAtHit r i) / (∑ i : Fin m, reciprocalRank r i)) *
      degreeOneNormalizedRankGain r (min C K) := by
  by_cases hm : m = 0
  · subst m
    simp [averagePrecisionAt, degreeOneNormalizedRankGain]
  · have hmPos : 0 < m := Nat.pos_of_ne_zero hm
    have hCReal : (C : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hC)
    have hH : idealReciprocalRankGain (min C K) ≠ 0 :=
      ne_of_gt (idealReciprocalRankGain_pos (lt_min hC hK))
    have hRR : (∑ i : Fin m, reciprocalRank r i) ≠ 0 := by
      apply ne_of_gt
      exact Finset.sum_pos
        (fun i _ => by
          have hri : 0 < (r i : ℝ) := by exact_mod_cast hr i
          exact one_div_pos.mpr hri)
        ⟨⟨0, hmPos⟩, Finset.mem_univ _⟩
    rw [H_one]
    unfold averagePrecisionAt degreeOneNormalizedRankGain
    field_simp [hCReal, hH, hRR]

#print axioms ap_eq_weighted_hit_order_mul_nrrgOne

end

end NRRGChain.APFactorization
