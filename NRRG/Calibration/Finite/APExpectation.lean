import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.BenchmarkExactMoment

/-!
# Exact finite calibration: AP expectation

Reuse the original two-stage calibration law: uniform hit count in
`Fin (C + 1)`, followed by a uniform rank subset of that cardinality.
The first AP moment is expressed exactly using ordered rank pairs and
finite inclusion probabilities. No asymptotic approximation is used.
-/

namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

/-- Expectation under the original finite calibration law.
Its probability interpretation requires `C ≤ K`. -/
def finiteCalibrationMean (C K : ℕ) (f : Finset (Fin K) → ℝ) : ℝ :=
  (∑ m : Fin (C + 1), maskMean K m.val f) / ((C : ℝ) + 1)

/-- First moment of average precision. -/
def finiteCalibrationAPMean (C K : ℕ) : ℝ :=
  finiteCalibrationMean C K (ap C)

/-- Exact conditional first moment of AP. -/
theorem conditional_ap_first_moment_exact {C K m : ℕ} (hm : m ≤ K) :
    maskMean K m (ap C) =
      ∑ r : Fin K, ∑ t : Fin K,
        ((m.choose ({r,t} : Finset (Fin K)).card : ℝ) /
          (K.choose ({r,t} : Finset (Fin K)).card : ℝ)) *
          (if t ≤ r then 1 / ((C : ℝ) * ((r.val : ℝ) + 1)) else 0) := by
  have h : (ap C : Finset (Fin K) → ℝ) = orderedPairAP C := by
    funext R
    exact (orderedPairAP_eq_filtered C R).symm
  rw [h]
  exact maskMean_orderedPairAP hm C

/-- Exact unconditional AP expectation, retaining the hit-count average. -/
theorem finiteCalibrationAPMean_exact {C K : ℕ} (hCK : C ≤ K) :
    finiteCalibrationAPMean C K =
      (∑ m : Fin (C + 1), ∑ r : Fin K, ∑ t : Fin K,
        ((m.val.choose ({r,t} : Finset (Fin K)).card : ℝ) /
          (K.choose ({r,t} : Finset (Fin K)).card : ℝ)) *
          (if t ≤ r then 1 / ((C : ℝ) * ((r.val : ℝ) + 1)) else 0)) /
        ((C : ℝ) + 1) := by
  unfold finiteCalibrationAPMean finiteCalibrationMean
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  exact conditional_ap_first_moment_exact (le_trans (by omega : m.val ≤ C) hCK)

/-- Compatibility with the already established AP second moment. -/
theorem finiteCalibrationMean_ap_square (C K : ℕ) :
    finiteCalibrationMean C K (fun R => (ap C R) ^ 2) =
      benchmarkAPSecondMoment C K := by
  rfl

end
end NRRGProportionalCutoff
