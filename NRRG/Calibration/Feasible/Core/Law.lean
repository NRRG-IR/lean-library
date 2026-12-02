import NRRG.Calibration.Proportional.CenteredOptimality
import NRRG.Cutoff.Feasible.Limits

/-! Unified feasible calibration law, retaining the original score capacity. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

/-- Maximum feasible number of relevant hits. -/
def feasibleHitCapacity (C K : ℕ) : ℕ := min C K

/-- Expectation over feasible hit counts and uniform masks. -/
def feasibleCalibrationMean (C K : ℕ) (f : Finset (Fin K) → ℝ) : ℝ :=
  finiteCalibrationMean (feasibleHitCapacity C K) K f

/-- Variance under the same feasible probability law. -/
def feasibleCalibrationVariance (C K : ℕ) (f : Finset (Fin K) → ℝ) : ℝ :=
  finiteCalibrationVariance (feasibleHitCapacity C K) K f

/-- Alternative score retaining the full relevance capacity in the denominator.
This is distinct from the existing cutoff-normalized `nrrg` below capacity. -/
def fullCapacityNRRG {K : ℕ} (C : ℕ) (s : ℝ) (R : Finset (Fin K)) : ℝ :=
  (∑ r ∈ R, rank r ^ (-s)) / harmonic C s

theorem feasibleHitCapacity_le_cutoff (C K : ℕ) : feasibleHitCapacity C K ≤ K :=
  min_le_right C K

theorem feasibleHitCapacity_le_capacity (C K : ℕ) : feasibleHitCapacity C K ≤ C :=
  min_le_left C K

theorem feasibleCalibrationMean_const (C K : ℕ) (a : ℝ) :
    feasibleCalibrationMean C K (fun _ => a) = a :=
  finiteCalibrationMean_const (feasibleHitCapacity_le_cutoff C K) a

theorem feasibleCalibrationMean_add (C K : ℕ) (f g : Finset (Fin K) → ℝ) :
    feasibleCalibrationMean C K (fun R => f R + g R) =
      feasibleCalibrationMean C K f + feasibleCalibrationMean C K g :=
  finiteCalibrationMean_add (feasibleHitCapacity C K) K f g

theorem feasibleCalibrationMean_nonneg (C K : ℕ) (f : Finset (Fin K) → ℝ)
    (hf : ∀ R, 0 ≤ f R) : 0 ≤ feasibleCalibrationMean C K f := by
  unfold feasibleCalibrationMean finiteCalibrationMean maskMean
  exact div_nonneg (Finset.sum_nonneg (fun m _ =>
    div_nonneg (Finset.sum_nonneg (fun R _ => hf R)) (by positivity))) (by positivity)

theorem feasibleCalibrationMean_mono (C K : ℕ) (f g : Finset (Fin K) → ℝ)
    (h : ∀ R, f R ≤ g R) : feasibleCalibrationMean C K f ≤ feasibleCalibrationMean C K g := by
  unfold feasibleCalibrationMean finiteCalibrationMean
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun m _ => maskMean_mono (fun R _ => h R))) (by positivity)

theorem feasibleCalibrationVariance_nonneg (C K : ℕ) (f : Finset (Fin K) → ℝ) :
    0 ≤ feasibleCalibrationVariance C K f :=
  finiteCalibrationVariance_nonneg (feasibleHitCapacity C K) K f

theorem feasibleCalibrationVariance_exact (C K : ℕ) (f : Finset (Fin K) → ℝ) :
    feasibleCalibrationVariance C K f =
      feasibleCalibrationMean C K (fun R => f R ^ 2) - (feasibleCalibrationMean C K f) ^ 2 :=
  finiteCalibrationVariance_eq_second_sub_mean_sq (feasibleHitCapacity_le_cutoff C K) f

theorem feasibleCalibrationMean_eq {C K : ℕ} (hCK : C ≤ K) (f : Finset (Fin K) → ℝ) :
    feasibleCalibrationMean C K f = finiteCalibrationMean C K f := by
  simp only [feasibleCalibrationMean, feasibleHitCapacity, min_eq_left hCK]

theorem feasibleCalibrationVariance_eq {C K : ℕ} (hCK : C ≤ K) (f : Finset (Fin K) → ℝ) :
    feasibleCalibrationVariance C K f = finiteCalibrationVariance C K f := by
  simp only [feasibleCalibrationVariance, feasibleHitCapacity, min_eq_left hCK]

theorem fullCapacityNRRG_eq {C K : ℕ} (hCK : C ≤ K) (s : ℝ) (R : Finset (Fin K)) :
    fullCapacityNRRG C s R = nrrg C s R := by
  simp only [fullCapacityNRRG, nrrg, min_eq_left hCK]

theorem feasibleCalibrationMean_residual_square (C K : ℕ) (s : ℝ) :
    feasibleCalibrationMean C K (fun R => (nrrg C s R - ap C R) ^ 2) = feasibleMSE C K s := by
  rfl

end
end NRRGProportionalCutoff
