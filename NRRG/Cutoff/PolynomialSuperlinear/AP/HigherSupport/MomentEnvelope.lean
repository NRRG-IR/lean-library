import NRRG.Cutoff.PolynomialSuperlinear.AP.HigherSupport.Envelope

/-!
# AP higher-support moment envelope

Transfer the unrestricted-square estimate to the exact hockey-stick
second-moment contributions for support sizes three and four.
This is a finite theorem, without asymptotic claims.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The contribution of a support class to the exact benchmark AP second moment. -/
def apSupportMomentContribution (C K d : ℕ) : ℝ :=
  (((C + 1).choose (d + 1) : ℝ) /
    (((C : ℝ) + 1) * (K.choose d : ℝ))) *
    apSupportClassWeight C K d

/-- The unrestricted square controls every weighted support contribution. -/
theorem apSupportMomentContribution_le_weightSquare (C K d : ℕ) :
    apSupportMomentContribution C K d ≤
      (((C + 1).choose (d + 1) : ℝ) /
        (((C : ℝ) + 1) * (K.choose d : ℝ))) *
      (∑ p : Fin K × Fin K,
        rankErrorWeight C (fun _ => (0 : ℝ)) p) ^ 2 := by
  unfold apSupportMomentContribution
  exact mul_le_mul_of_nonneg_left
    (apSupportClassWeight_le_weightSquare C K d)
    (apHockeyStickCoefficient_nonneg C K d)

/-- The combined three- and four-rank moment contribution is bounded by
    the sum of their exact combinatorial coefficients times one square. -/
theorem apHigherSupportMomentContribution_le_weightSquare (C K : ℕ) :
    apSupportMomentContribution C K 3 +
        apSupportMomentContribution C K 4 ≤
      ( (((C + 1).choose 4 : ℝ) /
          (((C : ℝ) + 1) * (K.choose 3 : ℝ))) +
        (((C + 1).choose 5 : ℝ) /
          (((C : ℝ) + 1) * (K.choose 4 : ℝ))) ) *
      (∑ p : Fin K × Fin K,
        rankErrorWeight C (fun _ => (0 : ℝ)) p) ^ 2 := by
  have h3 := apSupportMomentContribution_le_weightSquare C K 3
  have h4 := apSupportMomentContribution_le_weightSquare C K 4
  calc
    apSupportMomentContribution C K 3 +
        apSupportMomentContribution C K 4 ≤
      (((C + 1).choose 4 : ℝ) /
          (((C : ℝ) + 1) * (K.choose 3 : ℝ))) *
        (∑ p : Fin K × Fin K,
          rankErrorWeight C (fun _ => (0 : ℝ)) p) ^ 2 +
      (((C + 1).choose 5 : ℝ) /
          (((C : ℝ) + 1) * (K.choose 4 : ℝ))) *
        (∑ p : Fin K × Fin K,
          rankErrorWeight C (fun _ => (0 : ℝ)) p) ^ 2 := add_le_add h3 h4
    _ = _ := by ring

end
end NRRGProportionalCutoff
