import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.AsymptoticSandwich

/-!
# Bounded-moment criterion for asymptotic risk equivalence

A practical consequence of the parameterized Young sandwich: boundedness
(or convergence) of the principal normalized second moment and a vanishing
Young parameter imply that the principal Young remainder vanishes.
The auxiliary moment must vanish faster than the chosen parameter.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- A convergent principal second moment, a vanishing Young parameter,
and a negligible auxiliary second moment relative to that parameter
imply asymptotic equivalence of the risk and principal moment. -/
theorem risk_sub_secondMoment_tendsto_zero_of_convergent_principal
    (N A R ε : ℕ → ℝ) (L : ℝ)
    (hsandwich : ∀ᶠ C in Filter.atTop,
      (1 - ε C) * N C + (1 - 1 / ε C) * A C ≤ R C ∧
      R C ≤ (1 + ε C) * N C + (1 + 1 / ε C) * A C)
    (hN : Filter.Tendsto N Filter.atTop (nhds L))
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hAdiv : Filter.Tendsto (fun C => A C / ε C) Filter.atTop (nhds 0))
    (hA : Filter.Tendsto A Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun C => R C - N C) Filter.atTop (nhds 0) := by
  have hsmallN : Filter.Tendsto (fun C => ε C * N C)
      Filter.atTop (nhds 0) := by
    convert hε.mul hN using 1; simp
  exact risk_sub_secondMoment_tendsto_zero_of_young_remainders
    N A R ε hsandwich hsmallN hAdiv hA

/-- If the principal normalized second moment converges, then the
normalized risk converges to the same limit under the Young conditions. -/
theorem risk_tendsto_of_convergent_principal
    (N A R ε : ℕ → ℝ) (L : ℝ)
    (hsandwich : ∀ᶠ C in Filter.atTop,
      (1 - ε C) * N C + (1 - 1 / ε C) * A C ≤ R C ∧
      R C ≤ (1 + ε C) * N C + (1 + 1 / ε C) * A C)
    (hN : Filter.Tendsto N Filter.atTop (nhds L))
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hAdiv : Filter.Tendsto (fun C => A C / ε C) Filter.atTop (nhds 0))
    (hA : Filter.Tendsto A Filter.atTop (nhds 0)) :
    Filter.Tendsto R Filter.atTop (nhds L) := by
  have hdiff := risk_sub_secondMoment_tendsto_zero_of_convergent_principal
    N A R ε L hsandwich hN hε hAdiv hA
  have hsum := hdiff.add hN
  convert hsum using 1 <;> simp

end
end NRRGProportionalCutoff
