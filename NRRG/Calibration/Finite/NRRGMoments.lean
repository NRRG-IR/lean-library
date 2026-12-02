import NRRG.Calibration.Finite.APVariancePositive
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.QuadraticHarmonicIdentification

/-! Exact finite NRRG first moment and variance under the original calibration law. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

def finiteCalibrationNRRGMean (C K : ℕ) (s : ℝ) : ℝ :=
  finiteCalibrationMean C K (nrrg C s)

def finiteCalibrationNRRGVariance (C K : ℕ) (s : ℝ) : ℝ :=
  finiteCalibrationVariance C K (nrrg C s)

/-- Conditional first moment of the raw NRRG score. -/
theorem conditional_nrrg_mean_harmonic {C K m : ℕ}
    (hm : m ≤ K) (hCK : C ≤ K) (s : ℝ) :
    maskMean K m (nrrg C s) =
      ((m : ℝ) / K) * (harmonic K s / harmonic C s) := by
  have hrewrite : (nrrg C s : Finset (Fin K) → ℝ) =
      (fun R => (∑ r ∈ R, rank r ^ (-s)) * (harmonic C s)⁻¹) := by
    funext R
    simp only [nrrg, Nat.min_eq_left hCK, div_eq_mul_inv]
  rw [hrewrite, maskMean_mul_const, maskMean_weighted hm]
  change ((m : ℝ) / K) * harmonic K s * (harmonic C s)⁻¹ = _
  simp only [div_eq_mul_inv]
  ring

/-- Exact unconditional first moment, including K = 1. -/
theorem finiteCalibrationNRRGMean_harmonic {C K : ℕ}
    (hK : 0 < K) (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationNRRGMean C K s =
      ((C : ℝ) / (2 * (K : ℝ))) * (harmonic K s / harmonic C s) := by
  let H := harmonic K s / harmonic C s
  have hs : (∑ m : Fin (C + 1), maskMean K m.val (nrrg C s)) =
      ∑ m ∈ Finset.range (C + 1), ((m : ℝ) / K) * H := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro m _
    exact conditional_nrrg_mean_harmonic (le_trans (by omega : m.val ≤ C) hCK) hCK s
  unfold finiteCalibrationNRRGMean finiteCalibrationMean
  rw [hs, ← Finset.sum_mul]
  calc
    _ = ((∑ m ∈ Finset.range (C + 1), (m : ℝ) / K) / ((C : ℝ) + 1)) * H := by ring
    _ = _ := by
      change ((∑ m ∈ Finset.range (C + 1), (m : ℝ) / K) / ((C : ℝ) + 1)) * H =
        ((C : ℝ) / (2 * (K : ℝ))) * H
      rw [hitCount_average_single_coefficient C K hK]

/-- Compatibility with the established second moment. -/
theorem finiteCalibrationMean_nrrg_square (C K : ℕ) (s : ℝ) :
    finiteCalibrationMean C K (fun R => (nrrg C s R) ^ 2) =
      benchmarkNRRGSecondMoment C K s := by rfl

theorem finiteCalibrationNRRGVariance_exact {C K : ℕ}
    (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationNRRGVariance C K s = benchmarkNRRGSecondMoment C K s -
      (finiteCalibrationNRRGMean C K s) ^ 2 := by
  unfold finiteCalibrationNRRGVariance finiteCalibrationNRRGMean
  rw [finiteCalibrationVariance_eq_second_sub_mean_sq hCK, finiteCalibrationMean_nrrg_square]

/-- Exact harmonic variance with no remaining configuration or hit-count sum. -/
theorem finiteCalibrationNRRGVariance_harmonic {C K : ℕ}
    (hCK : C ≤ K) (hK : 2 ≤ K) (s : ℝ) :
    finiteCalibrationNRRGVariance C K s =
      ((C : ℝ) / (2 * (K : ℝ)) -
        (C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))) *
        (harmonic K (2 * s) / (harmonic C s) ^ 2) +
      ((C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1)) -
        ((C : ℝ) / (2 * (K : ℝ))) ^ 2) *
        (harmonic K s / harmonic C s) ^ 2 := by
  rw [finiteCalibrationNRRGVariance_exact hCK s,
    benchmarkNRRGSecondMoment_harmonic_closed C K s hK hCK,
    finiteCalibrationNRRGMean_harmonic (by omega : 0 < K) hCK s]
  simp only [div_eq_mul_inv]
  ring

theorem finiteCalibrationNRRGVariance_nonneg (C K : ℕ) (s : ℝ) :
    0 ≤ finiteCalibrationNRRGVariance C K s :=
  finiteCalibrationVariance_nonneg C K (nrrg C s)

end
end NRRGProportionalCutoff
