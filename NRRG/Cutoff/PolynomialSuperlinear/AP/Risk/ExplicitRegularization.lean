import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.RegularizedYoungCriterion

/-!
# Explicit positive regularization for the Young risk criterion

Choosing `δ C = 1 / ((C : ℝ) + 1)` eliminates the need to supply an
auxiliary regularization sequence and its limit separately.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- A strictly positive regularization at every natural capacity. -/
def youngCapacityRegularizer (C : ℕ) : ℝ := 1 / ((C : ℝ) + 1)

/-- Positivity holds even at capacity zero. -/
theorem youngCapacityRegularizer_pos (C : ℕ) :
    0 < youngCapacityRegularizer C := by
  unfold youngCapacityRegularizer
  positivity

/-- The explicit regularizer tends to zero along natural capacities. -/
theorem youngCapacityRegularizer_tendsto_zero :
    Filter.Tendsto youngCapacityRegularizer Filter.atTop (nhds 0) := by
  have hcast : Filter.Tendsto (fun C : ℕ => (C : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop (R := ℝ)
  have htop : Filter.Tendsto (fun C : ℕ => (C : ℝ) + 1)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 (fun b => ?_)
    filter_upwards [Filter.tendsto_atTop.1 hcast b] with C hC
    linarith
  have hinv : Filter.Tendsto (fun C : ℕ => ((C : ℝ) + 1)⁻¹)
      Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp htop
  change Filter.Tendsto (fun C : ℕ => 1 / ((C : ℝ) + 1))
    Filter.atTop (nhds 0)
  simpa only [one_div] using hinv

/-- The normalized risk inherits the limiting principal moment, without
requiring eventual positivity of the normalized auxiliary moment. -/
theorem risk_tendsto_of_explicit_regularized_young
    (N A R : ℕ → ℝ) (L : ℝ)
    (hsandwich : ∀ᶠ C in Filter.atTop,
      (1 - Real.sqrt (A C + youngCapacityRegularizer C)) * N C +
          (1 - 1 / Real.sqrt (A C + youngCapacityRegularizer C)) * A C ≤ R C ∧
      R C ≤ (1 + Real.sqrt (A C + youngCapacityRegularizer C)) * N C +
          (1 + 1 / Real.sqrt (A C + youngCapacityRegularizer C)) * A C)
    (hN : Filter.Tendsto N Filter.atTop (nhds L))
    (hAnonneg : ∀ C, 0 ≤ A C)
    (hA : Filter.Tendsto A Filter.atTop (nhds 0)) :
    Filter.Tendsto R Filter.atTop (nhds L) := by
  exact risk_tendsto_of_regularized_sqrt_auxiliary
    N A R youngCapacityRegularizer L hsandwich hN hAnonneg
    youngCapacityRegularizer_pos hA youngCapacityRegularizer_tendsto_zero

end
end NRRGProportionalCutoff
