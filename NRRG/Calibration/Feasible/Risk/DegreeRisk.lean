import NRRG.Calibration.Feasible.FixedSurplus.Global

/-! Collection I — Phase III.5F.1: exact degree-dependent actual risk. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

def feasibleDegreeRisk (C K : ℕ) (s : ℝ) : ℝ :=
  feasibleCalibrationMean C K (fun R => (fullCapacityNRRG C s R)^2) -
  feasibleCalibrationMean C K (fun R => (ap C R * fullCapacityNRRG C s R) * 2)

theorem feasibleFullMSE_degreeRisk (C K : ℕ) (s : ℝ) :
    feasibleFullMSE C K s = feasibleDegreeRisk C K s +
      feasibleCalibrationMean C K (fun R => (ap C R)^2) := by
  unfold feasibleFullMSE feasibleDegreeRisk
  rw [show (fun R : Finset (Fin K) => (fullCapacityNRRG C s R - ap C R)^2) =
    (fun R => ((fullCapacityNRRG C s R)^2 -
      (ap C R * fullCapacityNRRG C s R) * 2) + (ap C R)^2) from by
        funext R; ring]
  unfold feasibleCalibrationMean
  change (∑ m : Fin (feasibleHitCapacity C K + 1),
    maskMean K m.val (fun R => ((fullCapacityNRRG C s R)^2 -
      (ap C R * fullCapacityNRRG C s R) * 2) + (ap C R)^2)) /
      ((feasibleHitCapacity C K : ℝ) + 1) = _
  simp only [maskMean_add, maskMean_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, add_div, sub_div]
  rfl

theorem feasibleDegreeRisk_closed (C K : ℕ) (s : ℝ) :
    feasibleDegreeRisk C K s =
      (∑ r : Fin K, ∑ t : Fin K,
        feasibleInclusion C K (({r} : Finset (Fin K)) ∪ {t}).card *
          (feasibleScoreWeight C s r * feasibleScoreWeight C s t)) -
      (∑ p : Fin K × Fin K, ∑ r : Fin K,
        feasibleInclusion C K (({p.1,p.2} : Finset (Fin K)) ∪ {r}).card *
          (feasibleAPWeight C p * feasibleScoreWeight C s r)) * 2 := by
  have h (f : Finset (Fin K) → ℝ) :
      feasibleCalibrationMean C K (fun R => f R * 2) =
        feasibleCalibrationMean C K f * 2 := by
    unfold feasibleCalibrationMean
    change (∑ m : Fin (feasibleHitCapacity C K + 1),
      maskMean K m.val (fun R => f R * 2)) /
        ((feasibleHitCapacity C K : ℝ) + 1) =
      ((∑ m : Fin (feasibleHitCapacity C K + 1), maskMean K m.val f) /
        ((feasibleHitCapacity C K : ℝ) + 1)) * 2
    simp only [maskMean_mul_const, ← Finset.sum_mul]
    ring
  unfold feasibleDegreeRisk
  rw [h, feasible_fullNRRG_secondMoment_exact, feasible_ap_fullNRRG_crossMoment_exact]

theorem feasibleFullMSE_degreeRisk_difference (C K : ℕ) (s t : ℝ) :
    feasibleFullMSE C K s - feasibleFullMSE C K t =
      feasibleDegreeRisk C K s - feasibleDegreeRisk C K t := by
  rw [feasibleFullMSE_degreeRisk, feasibleFullMSE_degreeRisk]
  ring

theorem feasibleFullMSE_degreeRisk_le_iff (C K : ℕ) (s t : ℝ) :
    feasibleFullMSE C K s ≤ feasibleFullMSE C K t ↔
      feasibleDegreeRisk C K s ≤ feasibleDegreeRisk C K t := by
  rw [feasibleFullMSE_degreeRisk, feasibleFullMSE_degreeRisk]
  exact add_le_add_iff_right _

theorem feasibleFullMSE_degreeRisk_min_iff (C K : ℕ) (s : ℝ) :
    (∀ t : ℝ, feasibleFullMSE C K s ≤ feasibleFullMSE C K t) ↔
      (∀ t : ℝ, feasibleDegreeRisk C K s ≤ feasibleDegreeRisk C K t) := by
  constructor
  · intro h t
    exact (feasibleFullMSE_degreeRisk_le_iff C K s t).mp (h t)
  · intro h t
    exact (feasibleFullMSE_degreeRisk_le_iff C K s t).mpr (h t)

end
end NRRGProportionalCutoff
