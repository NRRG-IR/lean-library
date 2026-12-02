import NRRG.Calibration.Feasible.Inclusion.APInteractionHarmonic

/-! Collection I — Phase III.5F.2C: exact harmonic risk reduction. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

def feasibleEulerSum (K : ℕ) (s : ℝ) : ℝ :=
  ∑ r : Fin K, harmonic (r.val + 1) 1 * rank r ^ (-s)

def feasibleAPConstant (C K : ℕ) : ℝ :=
  feasibleInclusion C K 3 * (K : ℝ) +
    (feasibleInclusion C K 2 - feasibleInclusion C K 3) * (1 + 2 * harmonic K 1)

def feasibleAPHarmonicCoefficient (C K : ℕ) : ℝ :=
  feasibleInclusion C K 2 - feasibleInclusion C K 3

def feasibleAPReciprocalCoefficient (C K : ℕ) : ℝ :=
  feasibleInclusion C K 1 - 2 * feasibleInclusion C K 2 + feasibleInclusion C K 3

theorem feasibleAPInteraction_basis {K : ℕ} (C : ℕ) (r : Fin K) :
    feasibleAPInteraction C r =
      (feasibleAPConstant C K - feasibleAPHarmonicCoefficient C K * harmonic (r.val + 1) 1 +
        feasibleAPReciprocalCoefficient C K / rank r) / (C : ℝ) := by
  rw [feasibleAPInteraction_harmonic]
  unfold feasibleAPConstant feasibleAPHarmonicCoefficient feasibleAPReciprocalCoefficient
  ring

theorem feasibleRankPower_shift {K : ℕ} (r : Fin K) (s : ℝ) :
    rank r ^ (-s) / rank r = rank r ^ (-(s + 1)) := by
  have hp : 0 < rank r := by unfold rank; positivity
  rw [div_eq_mul_inv, ← Real.rpow_neg_one (rank r), ← Real.rpow_add hp]
  congr 1
  ring

theorem feasible_ap_fullNRRG_crossMoment_harmonic (C K D : ℕ) (s : ℝ) :
    feasibleCalibrationMean C K (fun R => ap C R * fullCapacityNRRG D s R) =
      (feasibleAPConstant C K * harmonic K s -
        feasibleAPHarmonicCoefficient C K * feasibleEulerSum K s +
        feasibleAPReciprocalCoefficient C K * harmonic K (s + 1)) /
        ((C : ℝ) * harmonic D s) := by
  rw [feasible_ap_fullNRRG_crossMoment_rankwise]
  have h (r : Fin K) : feasibleAPInteraction C r * feasibleScoreWeight D s r =
      (feasibleAPConstant C K * rank r ^ (-s) -
        feasibleAPHarmonicCoefficient C K * (harmonic (r.val + 1) 1 * rank r ^ (-s)) +
        feasibleAPReciprocalCoefficient C K * rank r ^ (-(s + 1))) /
        ((C : ℝ) * harmonic D s) := by
    rw [feasibleAPInteraction_basis, feasibleScoreWeight, ← feasibleRankPower_shift]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum]
  rfl

theorem feasible_fullNRRG_secondMoment_reduced (C K D : ℕ) (s : ℝ) :
    feasibleCalibrationMean C K (fun R => (fullCapacityNRRG D s R)^2) =
      feasibleInclusion C K 2 * feasibleFullTotal D K s ^ 2 +
      (feasibleInclusion C K 1 - feasibleInclusion C K 2) * feasibleFullSquareMass D K s := by
  rw [feasible_fullNRRG_secondMoment_exact]
  have h (r t : Fin K) :
      feasibleInclusion C K (({r} : Finset (Fin K)) ∪ {t}).card *
        (feasibleScoreWeight D s r * feasibleScoreWeight D s t) =
      feasibleInclusion C K 2 * (feasibleScoreWeight D s r * feasibleScoreWeight D s t) +
      (feasibleInclusion C K 1 - feasibleInclusion C K 2) *
        (if t = r then (feasibleScoreWeight D s r)^2 else 0) := by
    have hu : ({r} : Finset (Fin K)) ∪ {t} = {r,t} := by ext x; simp
    rw [hu]
    by_cases he : t = r
    · subst t
      simp; ring
    · simp [he, Ne.symm he, Finset.card_insert_of_notMem]
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold feasibleFullTotal feasibleFullSquareMass
  rw [pow_two, Finset.sum_mul]

theorem feasibleDegreeRisk_harmonic (C K : ℕ) (s : ℝ) :
    feasibleDegreeRisk C K s =
      feasibleInclusion C K 2 * (harmonic K s / harmonic C s)^2 +
      (feasibleInclusion C K 1 - feasibleInclusion C K 2) *
        (harmonic K (2 * s) / harmonic C s ^ 2) -
      2 * ((feasibleAPConstant C K * harmonic K s -
        feasibleAPHarmonicCoefficient C K * feasibleEulerSum K s +
        feasibleAPReciprocalCoefficient C K * harmonic K (s + 1)) /
        ((C : ℝ) * harmonic C s)) := by
  rw [feasibleDegreeRisk_closed,
    ← feasible_fullNRRG_secondMoment_exact,
    ← feasible_ap_fullNRRG_crossMoment_exact,
    feasible_fullNRRG_secondMoment_reduced,
    feasible_ap_fullNRRG_crossMoment_harmonic,
    feasibleFullTotal_eq, feasibleFullSquareMass_eq]
  ring

end
end NRRGProportionalCutoff
