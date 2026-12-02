import NRRG.Cutoff.PolynomialSuperlinear.AP.MixedMoment.RiskSandwich

/-!
# Asymptotic equivalence from a parameterized risk sandwich

An abstract squeeze principle for the eventual comparison of a squared-error
risk and its leading second moment. The hypotheses make the required
smallness of the Young-inequality remainders explicit.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- If a risk is sandwiched by the parameterized Young bounds, and both
Young remainders and the auxiliary second moment vanish, the risk and
principal second moment have the same limit after subtraction. -/
theorem risk_sub_secondMoment_tendsto_zero_of_young_remainders
    (N A R ε : ℕ → ℝ)
    (hsandwich : ∀ᶠ C in Filter.atTop,
      (1 - ε C) * N C + (1 - 1 / ε C) * A C ≤ R C ∧
      R C ≤ (1 + ε C) * N C + (1 + 1 / ε C) * A C)
    (hsmallN : Filter.Tendsto (fun C => ε C * N C) Filter.atTop (nhds 0))
    (hsmallA : Filter.Tendsto (fun C => A C / ε C) Filter.atTop (nhds 0))
    (hA : Filter.Tendsto A Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun C => R C - N C) Filter.atTop (nhds 0) := by
  have hlow : Filter.Tendsto
      (fun C => -(ε C * N C) + (A C - A C / ε C))
      Filter.atTop (nhds 0) := by
    simpa using hsmallN.neg.add (hA.sub hsmallA)
  have hupp : Filter.Tendsto
      (fun C => ε C * N C + (A C + A C / ε C))
      Filter.atTop (nhds 0) := by
    simpa using hsmallN.add (hA.add hsmallA)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
  · filter_upwards [hsandwich] with C hC
    have h := hC.1
    calc
      -(ε C * N C) + (A C - A C / ε C) =
          (1 - ε C) * N C + (1 - 1 / ε C) * A C - N C := by ring
      _ ≤ R C - N C := sub_le_sub_right h _
  · filter_upwards [hsandwich] with C hC
    have h := hC.2
    calc
      R C - N C ≤ (1 + ε C) * N C + (1 + 1 / ε C) * A C - N C :=
        sub_le_sub_right h _
      _ = ε C * N C + (A C + A C / ε C) := by ring

end
end NRRGProportionalCutoff
