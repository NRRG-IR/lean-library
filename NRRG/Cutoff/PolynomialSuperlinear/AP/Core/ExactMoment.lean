import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.Moment

/-!
# Exact conditional AP second moment

This theorem specializes the already-proved rank-pair second-moment identity
`maskMean_scoreError_square` to the zero linear score. It replaces the coarse
proxy bound with an exact finite expression involving at most four rank indices.
It does NOT establish the asymptotic little-o theorem.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators

noncomputable section

/-- Exact conditional second moment of AP, expressed through pairs of
ordered rank pairs and their inclusion probabilities. -/
theorem conditional_ap_second_moment_exact {C K m : ℕ}
    (hm : m ≤ K) :
    maskMean K m (fun R => (ap C R) ^ 2) =
      ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
        ((m.choose (({p.1,p.2} : Finset (Fin K)) ∪ {q.1,q.2}).card : ℝ) /
          (K.choose (({p.1,p.2} : Finset (Fin K)) ∪ {q.1,q.2}).card : ℝ)) *
          (rankErrorWeight C (fun _ => 0) p *
            rankErrorWeight C (fun _ => 0) q) := by
  classical
  have hap (R : Finset (Fin K)) : ap C R = orderedPairAP C R :=
    (orderedPairAP_eq_filtered C R).symm
  simp only [hap]
  simpa only [Finset.sum_const_zero, zero_sub, neg_sq] using
    (maskMean_scoreError_square hm C (fun _ : Fin K => (0 : ℝ)))

end
end NRRGProportionalCutoff
