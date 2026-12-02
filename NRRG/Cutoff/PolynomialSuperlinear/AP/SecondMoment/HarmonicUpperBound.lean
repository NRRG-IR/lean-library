import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.HarmonicVariance

/-!
# A finite, explicit upper bound for the conditional AP second moment

This module removes the finite-population correction from the preceding
variance identity. It does not assert any asymptotic statement.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The finite-population variance correction is bounded by twice the
sampling fraction times the population sum of squared weights. -/
theorem harmonic_variance_correction_le {K m : ℕ}
    (hk : 1 < K) (hm : m ≤ K) :
    ((m : ℝ) / K) * (1 - (m : ℝ) / K) *
        ((K : ℝ) / ((K : ℝ) - 1)) *
        ((∑ r : Fin K, (1 / rank r) ^ 2) -
          (∑ r : Fin K, 1 / rank r) ^ 2 / K) ≤
      2 * ((m : ℝ) / K) * (∑ r : Fin K, (1 / rank r) ^ 2) := by
  let a : ℝ := (m : ℝ) / K
  let b : ℝ := (K : ℝ) / ((K : ℝ) - 1)
  let v : ℝ := ∑ r : Fin K, (1 / rank r) ^ 2
  let d : ℝ := (∑ r : Fin K, 1 / rank r) ^ 2 / K
  have hK : (2 : ℝ) ≤ K := by exact_mod_cast hk
  have hKpos : (0 : ℝ) < K := by positivity
  have hden : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hmreal : (m : ℝ) ≤ K := by exact_mod_cast hm
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    exact (div_le_one hKpos).2 hmreal
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb2 : b ≤ 2 := by
    dsimp [b]
    apply (div_le_iff₀ hden).2
    nlinarith
  have hv : 0 ≤ v := by
    dsimp [v]
    apply Finset.sum_nonneg
    intro r hr
    positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hfirst : a * (1 - a) * b * (v - d) ≤ a * b * v := by
    have h1 : a * (1 - a) * b * (v - d) ≤ a * (1 - a) * b * v := by
      have hcoeff : 0 ≤ a * (1 - a) * b := by positivity
      exact mul_le_mul_of_nonneg_left (sub_le_self v hd) hcoeff
    have h2 : a * (1 - a) * b * v ≤ a * b * v := by
      have hcoeff : 0 ≤ a * b * v := by positivity
      nlinarith
    exact le_trans h1 h2
  have hsecond : a * b * v ≤ 2 * a * v := by
    have hcoeff : 0 ≤ a * v := mul_nonneg ha0 hv
    nlinarith
  change a * (1 - a) * b * (v - d) ≤ 2 * a * v
  exact le_trans hfirst hsecond

/-- A convenient finite bound requiring only the first and second
harmonic sums, without a finite-population correction term. -/
theorem conditional_ap_square_le_simple_harmonics {C K m : ℕ}
    (hC : 0 < C) (hk : 1 < K) (hm : m ≤ K) :
    maskMean K m (fun R => (ap C R) ^ 2) ≤
      (((m : ℝ) / C) ^ 2) *
        (((((m : ℝ) / K) * (∑ r : Fin K, 1 / rank r)) ^ 2) +
          2 * ((m : ℝ) / K) *
            (∑ r : Fin K, (1 / rank r) ^ 2)) := by
  have h := conditional_ap_square_le_harmonic_variance hC hk hm
  have hv := harmonic_variance_correction_le hk hm
  have hfactor : 0 ≤ (((m : ℝ) / C) ^ 2) := sq_nonneg _
  have hsum :
      (((((m : ℝ) / K) * (∑ r : Fin K, 1 / rank r)) ^ 2) +
        ((m : ℝ) / K) * (1 - (m : ℝ) / K) *
          ((K : ℝ) / ((K : ℝ) - 1)) *
          ((∑ r : Fin K, (1 / rank r) ^ 2) -
            (∑ r : Fin K, 1 / rank r) ^ 2 / K)) ≤
      (((((m : ℝ) / K) * (∑ r : Fin K, 1 / rank r)) ^ 2) +
        2 * ((m : ℝ) / K) *
          (∑ r : Fin K, (1 / rank r) ^ 2)) := by
    linarith only [hv]
  exact le_trans h (mul_le_mul_of_nonneg_left hsum hfactor)

end
end NRRGProportionalCutoff
