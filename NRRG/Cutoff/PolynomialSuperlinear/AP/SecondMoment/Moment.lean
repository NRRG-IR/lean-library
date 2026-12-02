import NRRG.Cutoff.PolynomialSuperlinear.Core.RiskDecomposition

/-!
# AP second moment: a finite bound from the existing proxy theorem

This is an intermediate finite-sample theorem, NOT the asymptotic AP
negligibility theorem. The existing `conditional_ap_proxy_bound` is too
coarse to imply the required little-o estimate for K = ceil(C^p).
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- A general second-moment estimate around a deterministic reference. -/
theorem maskMean_square_le_reference {K m : ℕ} (hm : m ≤ K)
    (f : Finset (Fin K) → ℝ) (b : ℝ) :
    maskMean K m (fun R => (f R) ^ 2) ≤
      2 * maskMean K m (fun R => (f R - b) ^ 2) + 2 * b ^ 2 := by
  have hpoint (R : Finset (Fin K)) :
      (f R) ^ 2 ≤ 2 * (f R - b) ^ 2 + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (f R - 2 * b)]
  have h := maskMean_mono (K := K) (m := m)
    (f := fun R => (f R) ^ 2)
    (g := fun R => 2 * (f R - b) ^ 2 + 2 * b ^ 2)
    (fun R _ => hpoint R)
  have hrewrite :
      maskMean K m (fun R => 2 * (f R - b) ^ 2 + 2 * b ^ 2) =
        2 * maskMean K m (fun R => (f R - b) ^ 2) + 2 * b ^ 2 := by
    rw [maskMean_add]
    have hmul :
        maskMean K m (fun R => 2 * (f R - b) ^ 2) =
          2 * maskMean K m (fun R => (f R - b) ^ 2) := by
      unfold maskMean
      rw [← Finset.mul_sum]
      ring
    rw [hmul, maskMean_const hm]
  rw [hrewrite] at h
  exact h

/-- AP second moment bounded by proxy error and squared proxy. -/
theorem conditional_ap_second_moment_bound {C K m : ℕ}
    (hC : 0 < C) (hk : 1 < K) (hm : m ≤ K) :
    maskMean K m (fun R => (ap C R) ^ 2) ≤
      2 * apErrorBound C K + 2 * (apProxy C K m) ^ 2 := by
  have h := maskMean_square_le_reference hm (ap C) (apProxy C K m)
  have hb := conditional_ap_proxy_bound hC hk hm
  unfold apErrorBound
  linarith

end
end NRRGProportionalCutoff
