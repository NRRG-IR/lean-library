import NRRG.Cutoff.PolynomialSuperlinear.AP.Support.Decomposition

/-!
# Signs and support restrictions of the exact AP rank-pair weights

At zero linear score, every ordered-pair error weight is nonpositive.
Consequently products of two such weights are nonnegative.  We also
show that support classes outside the range 1,...,4 vanish identically.
These are finite statements, not asymptotic estimates.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The AP contribution to an individual ordered-rank-pair error weight
is nonpositive when the linear score is zero. -/
theorem rankErrorWeight_zero_nonpos {C K : ℕ}
    (p : Fin K × Fin K) :
    rankErrorWeight C (fun _ => (0 : ℝ)) p ≤ 0 := by
  unfold rankErrorWeight
  have hdiv : 0 ≤ (1 : ℝ) / ((C : ℝ) * ((p.1.val : ℝ) + 1)) := by
    positivity
  split_ifs <;> simp_all

/-- Products of zero-score rank-pair error weights are nonnegative. -/
theorem rankErrorWeight_zero_mul_nonneg {C K : ℕ}
    (p q : Fin K × Fin K) :
    0 ≤ rankErrorWeight C (fun _ => (0 : ℝ)) p *
      rankErrorWeight C (fun _ => (0 : ℝ)) q := by
  exact mul_nonneg_of_nonpos_of_nonpos
    (rankErrorWeight_zero_nonpos p)
    (rankErrorWeight_zero_nonpos q)

/-- No ordered-pair product has empty support. -/
theorem apSupportClassMoment_zero (C K m : ℕ) :
    apSupportClassMoment C K m 0 = 0 := by
  classical
  unfold apSupportClassMoment
  apply Finset.sum_eq_zero
  intro p _
  apply Finset.sum_eq_zero
  intro q _
  have h := (apPairSupport_card_range p q).1
  simp [show (apPairSupport p q).card ≠ 0 by omega]

/-- Support cardinalities exceeding four contribute nothing. -/
theorem apSupportClassMoment_eq_zero_of_four_lt
    (C K m d : ℕ) (hd : 4 < d) :
    apSupportClassMoment C K m d = 0 := by
  classical
  unfold apSupportClassMoment
  apply Finset.sum_eq_zero
  intro p _
  apply Finset.sum_eq_zero
  intro q _
  have h := (apPairSupport_card_range p q).2
  simp [show (apPairSupport p q).card ≠ d by omega]

end
end NRRGProportionalCutoff
