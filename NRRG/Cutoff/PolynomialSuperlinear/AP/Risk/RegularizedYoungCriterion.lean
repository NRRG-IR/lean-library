import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.BoundedMomentCriterion

/-!
# Regularized square-root Young parameter

The parameter `sqrt (A C + δ C)` remains strictly positive even when the
auxiliary second moment `A C` vanishes. If both nonnegative sequences tend
to zero, the parameter and the Young quotient tend to zero.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The regularized Young quotient is bounded by its own denominator. -/
theorem regularized_young_quotient_le (a δ : ℝ)
    (ha : 0 ≤ a) (hδ : 0 < δ) :
    0 ≤ a / Real.sqrt (a + δ) ∧
      a / Real.sqrt (a + δ) ≤ Real.sqrt (a + δ) := by
  have had : 0 < a + δ := by linarith
  have hs : 0 < Real.sqrt (a + δ) := Real.sqrt_pos.2 had
  constructor
  · exact div_nonneg ha hs.le
  · apply (div_le_iff₀ hs).2
    rw [← pow_two, Real.sq_sqrt had.le]
    linarith

/-- The regularized Young parameter converges to zero. -/
theorem regularized_young_parameter_tendsto_zero
    (A δ : ℕ → ℝ)
    (hA : Filter.Tendsto A Filter.atTop (nhds 0))
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun C => Real.sqrt (A C + δ C))
      Filter.atTop (nhds 0) := by
  have hsum : Filter.Tendsto (fun C => A C + δ C)
      Filter.atTop (nhds 0) := by
    convert hA.add hδ using 1; simp
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsum

/-- No eventual strict positivity of `A` is needed: the regularization
controls the Young quotient even at zeros of the auxiliary moment. -/
theorem regularized_young_quotient_tendsto_zero
    (A δ : ℕ → ℝ)
    (hAnonneg : ∀ C, 0 ≤ A C)
    (hδpos : ∀ C, 0 < δ C)
    (hA : Filter.Tendsto A Filter.atTop (nhds 0))
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun C => A C / Real.sqrt (A C + δ C))
      Filter.atTop (nhds 0) := by
  have hsqrt := regularized_young_parameter_tendsto_zero A δ hA hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0)) hsqrt
  · filter_upwards [] with C
    exact (regularized_young_quotient_le (A C) (δ C)
      (hAnonneg C) (hδpos C)).1
  · filter_upwards [] with C
    exact (regularized_young_quotient_le (A C) (δ C)
      (hAnonneg C) (hδpos C)).2

/-- Risk equivalence with a regularized square-root Young parameter. -/
theorem risk_tendsto_of_regularized_sqrt_auxiliary
    (N A R δ : ℕ → ℝ) (L : ℝ)
    (hsandwich : ∀ᶠ C in Filter.atTop,
      (1 - Real.sqrt (A C + δ C)) * N C +
          (1 - 1 / Real.sqrt (A C + δ C)) * A C ≤ R C ∧
      R C ≤ (1 + Real.sqrt (A C + δ C)) * N C +
          (1 + 1 / Real.sqrt (A C + δ C)) * A C)
    (hN : Filter.Tendsto N Filter.atTop (nhds L))
    (hAnonneg : ∀ C, 0 ≤ A C)
    (hδpos : ∀ C, 0 < δ C)
    (hA : Filter.Tendsto A Filter.atTop (nhds 0))
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    Filter.Tendsto R Filter.atTop (nhds L) := by
  exact risk_tendsto_of_convergent_principal N A R
    (fun C => Real.sqrt (A C + δ C)) L
    hsandwich hN
    (regularized_young_parameter_tendsto_zero A δ hA hδ)
    (regularized_young_quotient_tendsto_zero A δ hAnonneg hδpos hA hδ)
    hA

end
end NRRGProportionalCutoff
