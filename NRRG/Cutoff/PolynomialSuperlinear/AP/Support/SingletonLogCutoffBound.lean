import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.ConsolidatedCutoff
import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.HarmonicFiniteBounds
import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.HarmonicLogBound
import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.CoefficientExact

/-!
# Explicit logarithmic bound for the singleton AP second-moment contribution

The exact singleton sampling coefficient is C/(2K). The squared
reciprocal-rank sum is bounded by the ordinary cutoff harmonic sum.
No sorry or additional axioms.
-/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

private theorem singleton_choose_two (C : ℕ) :
    ((C + 1).choose 2 : ℝ) * 2 = ((C : ℝ) + 1) * (C : ℝ) := by
  have h := Nat.add_one_mul_choose_eq C 1
  simp only [Nat.choose_one_right] at h
  have h' : ((C + 1 : ℕ) : ℝ) * (C : ℝ) =
      ((C + 1).choose 2 : ℝ) * 2 := by exact_mod_cast h
  push_cast at h'
  linarith

/-- The exact singleton coefficient, valid at any positive cutoff. -/
theorem apSingletonSamplingCoefficient_closed (C K : ℕ) (hK : 0 < K) :
    (((C + 1).choose 2 : ℝ) /
      (((C : ℝ) + 1) * (K.choose 1 : ℝ))) =
      (C : ℝ) / (2 * (K : ℝ)) := by
  have hC1 : ((C : ℝ) + 1) ≠ 0 := by positivity
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
  have hc := singleton_choose_two C
  simp only [Nat.choose_one_right]
  calc
    ((C + 1).choose 2 : ℝ) / (((C : ℝ) + 1) * (K : ℝ)) =
        (((C : ℝ) + 1) * (C : ℝ) / 2) /
          (((C : ℝ) + 1) * (K : ℝ)) := by
            congr 1
            apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
            nlinarith [hc]
    _ = (C : ℝ) / (2 * (K : ℝ)) := by
      field_simp [hC1, hK0]

/-- Singleton envelope normalized as a squared-reciprocal harmonic sum. -/
theorem apSecondMomentEnvelopeOne_normalized (C K : ℕ)
    (hC : 0 < C) (hK : 0 < K) :
    apSecondMomentEnvelopeOne C K =
      (1 / (2 * (C : ℝ) * (K : ℝ))) *
        (∑ r : Fin K, (1 / ((r.val : ℝ) + 1)) ^ 2) := by
  have hCr : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
  unfold apSecondMomentEnvelopeOne
  rw [apSingletonSamplingCoefficient_closed C K hK]
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  unfold rank
  field_simp [hCr, hKr, show (r.val : ℝ) + 1 ≠ 0 by positivity]

/-- Fully explicit singleton logarithmic cutoff bound. -/
theorem apSecondMomentEnvelopeOne_le_log_cutoff (C K : ℕ)
    (hC : 0 < C) (hK : 0 < K) :
    apSecondMomentEnvelopeOne C K ≤
      (1 + Real.log (K : ℝ)) / (2 * (C : ℝ) * (K : ℝ)) := by
  rw [apSecondMomentEnvelopeOne_normalized C K hC hK]
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hfactor : 0 ≤ (1 / (2 * (C : ℝ) * (K : ℝ))) := by positivity
  have hs := apCutoffReciprocalSquares_le_harmonic K
  have hh := apCutoffHarmonic_le_one_add_log K (by omega)
  have hmul := mul_le_mul_of_nonneg_left (le_trans hs hh) hfactor
  convert hmul using 1; ring

/-- Fully explicit unconditional AP second-moment cutoff bound. -/
theorem benchmarkAPSecondMoment_le_explicit_cutoff
    (C K : ℕ) (hCK : C ≤ K) (hC : 0 < C) (hK : 4 ≤ K) :
    benchmarkAPSecondMoment C K ≤
      (1 + Real.log (K : ℝ)) / (2 * (C : ℝ) * (K : ℝ)) +
      7 * (1 + Real.log (K : ℝ)) ^ 2 / (K : ℝ) ^ 2 +
      4 * (C : ℝ) * (4 + Real.log (K : ℝ)) / (K : ℝ) ^ 2 +
      (16 / 5 : ℝ) * (C : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
  calc
    benchmarkAPSecondMoment C K ≤
        apSecondMomentEnvelopeOne C K +
        7 * (1 + Real.log (K : ℝ)) ^ 2 / (K : ℝ) ^ 2 +
        4 * (C : ℝ) * (4 + Real.log (K : ℝ)) / (K : ℝ) ^ 2 +
        (16 / 5 : ℝ) * (C : ℝ) ^ 2 / (K : ℝ) ^ 2 :=
      benchmarkAPSecondMoment_le_consolidated_cutoff C K hCK hC hK
    _ ≤ _ := by
      gcongr
      exact apSecondMomentEnvelopeOne_le_log_cutoff C K hC (by omega)

end
end NRRGProportionalCutoff
