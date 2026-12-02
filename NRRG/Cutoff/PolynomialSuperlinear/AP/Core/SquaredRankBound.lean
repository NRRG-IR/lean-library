import NRRG.Cutoff.PolynomialSuperlinear.AP.Core.RankBound

/-!
# AP second moment controlled by a harmonic weighted-sampling moment

This module proves a sharp structural reduction, not yet the final asymptotic
little-o estimate. The remaining work is bounding the explicit double sum.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The AP rank bound can be squared without changing its direction. -/
theorem ap_square_le_hitcount_harmonic_square {C K : ℕ}
    (hC : 0 < C) (R : Finset (Fin K)) :
    (ap C R) ^ 2 ≤
      (((R.card : ℝ) / C) ^ 2) *
        (∑ r ∈ R, 1 / rank r) ^ 2 := by
  have hbound := ap_le_hitcount_harmonic hC R
  have hAP : 0 ≤ ap C R := by
    unfold ap
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro r hrR
      apply div_nonneg
      · exact_mod_cast Nat.zero_le (R.filter (fun i => i ≤ r)).card
      · unfold rank
        positivity
    · exact_mod_cast Nat.zero_le C
  have hsum : 0 ≤ (∑ r ∈ R, 1 / rank r) := by
    apply Finset.sum_nonneg
    intro r hr
    unfold rank
    positivity
  have hratio : 0 ≤ (R.card : ℝ) / C := by positivity
  have hrhs : 0 ≤ ((R.card : ℝ) / C) * (∑ r ∈ R, 1 / rank r) :=
    mul_nonneg hratio hsum
  nlinarith [mul_nonneg (sub_nonneg.mpr hbound) (add_nonneg hAP hrhs)]

/-- On a fixed-cardinality sampling layer, AP's second moment is bounded
by the second moment of the harmonic weighted sample. -/
theorem conditional_ap_square_le_harmonic_sample {C K m : ℕ}
    (hC : 0 < C) (hm : m ≤ K) :
    maskMean K m (fun R => (ap C R) ^ 2) ≤
      (((m : ℝ) / C) ^ 2) *
        (∑ r : Fin K, ∑ t : Fin K,
          ((m.choose ({r,t} : Finset (Fin K)).card : ℝ) /
            (K.choose ({r,t} : Finset (Fin K)).card : ℝ)) *
            ((1 / rank r) * (1 / rank t))) := by
  have hpoint (R : Finset (Fin K)) (hR : R ∈ masks K m) :
      (ap C R) ^ 2 ≤
        (((m : ℝ) / C) ^ 2) * (∑ r ∈ R, 1 / rank r) ^ 2 := by
    have hcard : R.card = m := (Finset.mem_powersetCard.mp hR).2
    simpa only [hcard] using ap_square_le_hitcount_harmonic_square hC R
  have hmono := maskMean_mono (K := K) (m := m)
    (f := fun R => (ap C R) ^ 2)
    (g := fun R => (((m : ℝ) / C) ^ 2) * (∑ r ∈ R, 1 / rank r) ^ 2)
    hpoint
  have hconst :
      maskMean K m (fun R => (((m : ℝ) / C) ^ 2) *
        (∑ r ∈ R, 1 / rank r) ^ 2) =
      (((m : ℝ) / C) ^ 2) *
        maskMean K m (fun R => (∑ r ∈ R, 1 / rank r) ^ 2) := by
    unfold maskMean
    rw [← Finset.mul_sum]
    ring
  rw [hconst, maskMean_weighted_square hm (fun r => 1 / rank r)] at hmono
  exact hmono

end
end NRRGProportionalCutoff
