import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.PolynomialTransfer
import NRRG.Cutoff.PolynomialSuperlinear.AP.MixedMoment.RiskSandwich

/-!
# Finite weighted aggregation of the conditional Young sandwich

The conditional inequalities are already proved in
`NRRGPolynomialSuperlinearAPMixedMomentRiskSandwich`.
This module transfers them through any finite nonnegative mixture of hit counts,
then connects the resulting bounds to the polynomial risk-transfer theorem.
The final theorem explicitly requires identification of the mixture's AP moment
with the previously formalized `benchmarkAPSecondMoment`.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- A finite nonnegative mixture of conditional moments. -/
def hitCountMixture (_C K : ℕ) (_s : ℝ)
    (weights : ℕ → ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (K + 1), weights m * f m

/-- Finite weighted aggregation preserves the conditional Young bounds. -/
theorem weighted_young_sandwich
    (C K : ℕ) (s ε : ℝ) (weights : ℕ → ℝ)
    (hε : 0 < ε) (hw : ∀ m, 0 ≤ weights m) :
    (1 - ε) *
        hitCountMixture C K s weights
          (fun m => maskMean K m (fun R => (nrrg C s R) ^ 2)) +
      (1 - 1 / ε) *
        hitCountMixture C K s weights
          (fun m => maskMean K m (fun R => (ap C R) ^ 2)) ≤
      hitCountMixture C K s weights
        (fun m => maskMean K m (fun R => (nrrg C s R - ap C R) ^ 2)) ∧
    hitCountMixture C K s weights
        (fun m => maskMean K m (fun R => (nrrg C s R - ap C R) ^ 2)) ≤
      (1 + ε) *
        hitCountMixture C K s weights
          (fun m => maskMean K m (fun R => (nrrg C s R) ^ 2)) +
      (1 + 1 / ε) *
        hitCountMixture C K s weights
          (fun m => maskMean K m (fun R => (ap C R) ^ 2)) := by
  have h := fun m => conditional_squared_error_parameterized_sandwich C K m s ε hε
  unfold hitCountMixture
  constructor
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m hm
    have hm' := mul_le_mul_of_nonneg_left (h m).1 (hw m)
    convert hm' using 1; ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m hm
    have hm' := mul_le_mul_of_nonneg_left (h m).2 (hw m)
    convert hm' using 1; ring

/-- The weighted aggregation gives the exact polynomial Young hypothesis
once its AP second moment is identified with the established benchmark moment. -/
theorem polynomial_weighted_young_sandwich
    (p : ℝ) (s : ℕ → ℝ) (weights : ℕ → ℕ → ℝ)
    (hw : ∀ C m, 0 ≤ weights C m)
    (hAP : ∀ (C : ℕ),
      (C : ℝ) ^ (p - 1 / p) *
        hitCountMixture C (Nat.ceil ((C : ℝ) ^ p)) (s C) (weights C)
          (fun m => maskMean (Nat.ceil ((C : ℝ) ^ p)) m
            (fun R => (ap C R) ^ 2)) = polynomialNormalizedAPMoment p C) :
    ∀ (C : ℕ), let K := Nat.ceil ((C : ℝ) ^ p)
      let ε := Real.sqrt (polynomialNormalizedAPMoment p C + youngCapacityRegularizer C)
      let N := (C : ℝ) ^ (p - 1 / p) *
        hitCountMixture C K (s C) (weights C)
          (fun m => maskMean K m (fun R => (nrrg C (s C) R) ^ 2))
      let R := (C : ℝ) ^ (p - 1 / p) *
        hitCountMixture C K (s C) (weights C)
          (fun m => maskMean K m (fun R => (nrrg C (s C) R - ap C R) ^ 2))
      (1 - ε) * N + (1 - 1 / ε) * polynomialNormalizedAPMoment p C ≤ R ∧
      R ≤ (1 + ε) * N + (1 + 1 / ε) * polynomialNormalizedAPMoment p C := by
  intro C
  dsimp
  have hpos : 0 < Real.sqrt (polynomialNormalizedAPMoment p C + youngCapacityRegularizer C) := by
    apply Real.sqrt_pos.2
    have ha := polynomialNormalizedAPMoment_nonneg p C
    have hd := youngCapacityRegularizer_pos C
    linarith
  have h := weighted_young_sandwich C (Nat.ceil ((C : ℝ) ^ p)) (s C)
    (Real.sqrt (polynomialNormalizedAPMoment p C + youngCapacityRegularizer C))
    (weights C) hpos (hw C)
  have hscale : 0 ≤ (C : ℝ) ^ (p - 1 / p) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  constructor
  · have hh := mul_le_mul_of_nonneg_left h.1 hscale
    rw [mul_add] at hh
    convert hh using 1; simp only [← hAP C]; ring
  · have hh := mul_le_mul_of_nonneg_left h.2 hscale
    rw [mul_add] at hh
    convert hh using 1; simp only [← hAP C]; ring

end
end NRRGProportionalCutoff
