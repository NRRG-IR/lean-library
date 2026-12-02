import NRRG.Cutoff.PolynomialSuperlinear.AP.MixedMoment.YoungBound

/-!
# Parameterized Young inequality for the mixed NRRG–AP moment

The free positive parameter allows an asymmetric allocation of the mixed
moment between the NRRG and AP second moments. No asymptotic conclusion is
asserted without a bound for the NRRG second moment.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Parameterized Young inequality, valid for arbitrary real inputs. -/
theorem nrrg_ap_parameterized_young (x y ε : ℝ) (hε : 0 < ε) :
    2 * (x * y) ≤ ε * x ^ 2 + y ^ 2 / ε := by
  have hsq := sq_nonneg (ε * x - y)
  calc
    2 * (x * y) ≤ (ε * x ^ 2 * ε + y ^ 2) / ε := by
      apply (le_div_iff₀ hε).2
      nlinarith [hsq]
    _ = ε * x ^ 2 + y ^ 2 / ε := by
      field_simp

/-- The corresponding lower bound, obtained by replacing `y` with `-y`. -/
theorem nrrg_ap_parameterized_young_lower (x y ε : ℝ) (hε : 0 < ε) :
    -(ε * x ^ 2 + y ^ 2 / ε) ≤ 2 * (x * y) := by
  have h := nrrg_ap_parameterized_young x (-y) ε hε
  have hsq : (-y) ^ 2 = y ^ 2 := by ring
  rw [hsq] at h
  nlinarith

/-- A tunable upper bound for the conditional NRRG–AP cross moment. -/
theorem conditional_nrrg_ap_parameterized_cross_le
    (C K m : ℕ) (s ε : ℝ) (hε : 0 < ε) :
    2 * maskMean K m (fun R => nrrg C s R * ap C R) ≤
      ε * maskMean K m (fun R => (nrrg C s R) ^ 2) +
        (maskMean K m (fun R => (ap C R) ^ 2)) / ε := by
  unfold maskMean
  have hsum :
      (∑ R ∈ masks K m, 2 * (nrrg C s R * ap C R)) ≤
        ∑ R ∈ masks K m,
          (ε * (nrrg C s R) ^ 2 + (ap C R) ^ 2 / ε) := by
    apply Finset.sum_le_sum
    intro R hR
    exact nrrg_ap_parameterized_young _ _ ε hε
  have hdiv := div_le_div_of_nonneg_right hsum
    (Nat.cast_nonneg (K.choose m) : (0 : ℝ) ≤ _)
  simpa only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
    div_eq_mul_inv, mul_add, mul_assoc, mul_left_comm, mul_comm] using hdiv

end
end NRRGProportionalCutoff
