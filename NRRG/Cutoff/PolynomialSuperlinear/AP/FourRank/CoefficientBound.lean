import NRRG.Cutoff.PolynomialSuperlinear.AP.FourRank.CoefficientExact

/-!
# Unconditional four-support sampling coefficient bound

For K ≥ 4, the exact coefficient is at most (16/5) C⁴/K⁴.
No new axioms or sorry.
-/

namespace NRRGProportionalCutoff
noncomputable section

private theorem four_denominator_comparison (K : ℕ) (hK : 4 ≤ K) :
    (K : ℝ) ^ 4 ≤
      16 * ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 2) * ((K : ℝ) - 3)) := by
  have ht : 0 ≤ (K : ℝ) - 4 := by
    have hk : (4 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hidentity :
      16 * ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 2) * ((K : ℝ) - 3)) -
          (K : ℝ) ^ 4 =
        15 * ((K : ℝ) - 4) ^ 4 + 144 * ((K : ℝ) - 4) ^ 3 +
          464 * ((K : ℝ) - 4) ^ 2 + 544 * ((K : ℝ) - 4) + 128 := by
    ring
  have hp : 0 ≤
      15 * ((K : ℝ) - 4) ^ 4 + 144 * ((K : ℝ) - 4) ^ 3 +
        464 * ((K : ℝ) - 4) ^ 2 + 544 * ((K : ℝ) - 4) + 128 := by
    positivity
  linarith

/-- The four-support coefficient is bounded by a quartic cutoff ratio. -/
theorem apFourRankSamplingCoefficient_le_polynomial (C K : ℕ)
    (hK : 4 ≤ K) :
    apFourRankSamplingCoefficient C K ≤
      (16 / 5 : ℝ) * (C : ℝ) ^ 4 / (K : ℝ) ^ 4 := by
  by_cases hC : C < 4
  · rw [apFourRankSamplingCoefficient_eq_zero_of_lt C K hC]
    positivity
  · have hcNat : 4 ≤ C := by omega
    have hc : (4 : ℝ) ≤ C := by exact_mod_cast hcNat
    have hk : (4 : ℝ) ≤ K := by exact_mod_cast hK
    have hc0 : (0 : ℝ) ≤ C := by positivity
    have hnum :
        (C : ℝ) * ((C : ℝ) - 1) * ((C : ℝ) - 2) * ((C : ℝ) - 3) ≤
          (C : ℝ) ^ 4 := by
      calc
        (C : ℝ) * ((C : ℝ) - 1) * ((C : ℝ) - 2) * ((C : ℝ) - 3) ≤
            (C : ℝ) * (C : ℝ) * (C : ℝ) * (C : ℝ) := by
              gcongr <;> linarith
        _ = (C : ℝ) ^ 4 := by ring
    have hk0 : (0 : ℝ) < (K : ℝ) := by linarith
    have hk1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
    have hk2 : (0 : ℝ) < (K : ℝ) - 2 := by linarith
    have hk3 : (0 : ℝ) < (K : ℝ) - 3 := by linarith
    have hdenpos : 0 <
        5 * ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 2) * ((K : ℝ) - 3)) := by
      positivity
    have hkpow : 0 < (K : ℝ) ^ 4 := by positivity
    have hcompare := four_denominator_comparison K hK
    rw [apFourRankSamplingCoefficient_closed C K hK]
    apply (div_le_div_iff₀ hdenpos hkpow).2
    have hnonneg : 0 ≤ (C : ℝ) ^ 4 := by positivity
    have hgap : 0 ≤
        (C : ℝ) ^ 4 *
          (16 * ((K : ℝ) * ((K : ℝ) - 1) * ((K : ℝ) - 2) * ((K : ℝ) - 3)) -
            (K : ℝ) ^ 4) := by
      exact mul_nonneg hnonneg (sub_nonneg.mpr hcompare)
    nlinarith [mul_nonneg (sub_nonneg.mpr hnum) (le_of_lt hkpow), hgap]

end
end NRRGProportionalCutoff
