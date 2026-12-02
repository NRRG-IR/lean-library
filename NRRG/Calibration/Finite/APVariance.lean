import NRRG.Calibration.Finite.APMeanHarmonic

/-! Exact finite calibration variance and its AP specialization. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

theorem finiteCalibrationMean_add (C K : ℕ) (f g : Finset (Fin K) → ℝ) :
    finiteCalibrationMean C K (fun R => f R + g R) =
      finiteCalibrationMean C K f + finiteCalibrationMean C K g := by
  simp only [finiteCalibrationMean, maskMean_add, Finset.sum_add_distrib, add_div]

theorem finiteCalibrationMean_sub (C K : ℕ) (f g : Finset (Fin K) → ℝ) :
    finiteCalibrationMean C K (fun R => f R - g R) =
      finiteCalibrationMean C K f - finiteCalibrationMean C K g := by
  simp only [finiteCalibrationMean, maskMean_sub, Finset.sum_sub_distrib, sub_div]

theorem finiteCalibrationMean_mul_const (C K : ℕ) (f : Finset (Fin K) → ℝ) (a : ℝ) :
    finiteCalibrationMean C K (fun R => f R * a) = finiteCalibrationMean C K f * a := by
  unfold finiteCalibrationMean
  simp_rw [maskMean_mul_const]
  rw [← Finset.sum_mul]
  ring

theorem finiteCalibrationMean_const {C K : ℕ} (hCK : C ≤ K) (a : ℝ) :
    finiteCalibrationMean C K (fun _ => a) = a := by
  unfold finiteCalibrationMean
  have h (m : Fin (C + 1)) : maskMean K m.val (fun _ => a) = a :=
    maskMean_const (le_trans (by omega : m.val ≤ C) hCK) a
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
  have hc : (C : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hc]

def finiteCalibrationVariance (C K : ℕ) (f : Finset (Fin K) → ℝ) : ℝ :=
  finiteCalibrationMean C K (fun R => (f R - finiteCalibrationMean C K f) ^ 2)

theorem finiteCalibrationVariance_eq_second_sub_mean_sq {C K : ℕ}
    (hCK : C ≤ K) (f : Finset (Fin K) → ℝ) :
    finiteCalibrationVariance C K f =
      finiteCalibrationMean C K (fun R => f R ^ 2) - (finiteCalibrationMean C K f) ^ 2 := by
  unfold finiteCalibrationVariance
  let a := finiteCalibrationMean C K f
  change finiteCalibrationMean C K (fun R => (f R - a) ^ 2) = _
  rw [show (fun R => (f R - a) ^ 2) =
    (fun R => (f R ^ 2 - f R * (2 * a)) + a ^ 2) by funext R; ring]
  rw [finiteCalibrationMean_add, finiteCalibrationMean_sub,
    finiteCalibrationMean_mul_const, finiteCalibrationMean_const hCK]
  change _ - a * (2 * a) + a ^ 2 = _ - a ^ 2
  ring

theorem finiteCalibrationVariance_nonneg (C K : ℕ) (f : Finset (Fin K) → ℝ) :
    0 ≤ finiteCalibrationVariance C K f := by
  unfold finiteCalibrationVariance finiteCalibrationMean maskMean
  positivity

def finiteCalibrationAPVariance (C K : ℕ) : ℝ :=
  finiteCalibrationVariance C K (ap C)

theorem finiteCalibrationAPVariance_exact {C K : ℕ} (hCK : C ≤ K) :
    finiteCalibrationAPVariance C K =
      benchmarkAPSecondMoment C K - (finiteCalibrationAPMean C K) ^ 2 := by
  unfold finiteCalibrationAPVariance
  rw [finiteCalibrationVariance_eq_second_sub_mean_sq hCK, finiteCalibrationMean_ap_square]; rfl

theorem finiteCalibrationAPVariance_harmonic {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (hK : 2 ≤ K) :
    finiteCalibrationAPVariance C K = benchmarkAPSecondMoment C K -
      (harmonic K 1 / (2 * (K : ℝ)) +
        ((C : ℝ) - 1) * ((K : ℝ) - harmonic K 1) /
          (3 * (K : ℝ) * ((K : ℝ) - 1))) ^ 2 := by
  rw [finiteCalibrationAPVariance_exact hCK, finiteCalibrationAPMean_harmonic hC hCK hK]

end
end NRRGProportionalCutoff
