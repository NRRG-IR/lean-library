import NRRG.Cutoff.Proportional.Convergence

/-!
# Polynomial superlinear cutoffs — exact conditional NRRG second moment

This file is the next dependency in the formalization. It proves an exact
finite-population identity, not the asymptotic classification theorem.
No `sorry` or additional axioms are introduced.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators

/-- Conditional second moment of the NRRG score, written as the sum of
its squared conditional mean and the finite-population variance. -/
theorem conditional_nrrg_second_moment {C K m : ℕ}
    (hk : 1 < K) (hm : m ≤ K) (s : ℝ) :
    maskMean K m (fun R => (nrrg C s R) ^ 2) =
      (((m : ℝ) / K) *
        (∑ r : Fin K, normalizedWeight C K s r)) ^ 2 +
      ((m : ℝ) / K) * (1 - (m : ℝ) / K) *
        ((K : ℝ) / ((K : ℝ) - 1)) *
        ((∑ r : Fin K, (normalizedWeight C K s r) ^ 2) -
          (∑ r : Fin K, normalizedWeight C K s r) ^ 2 / K) := by
  have hmean := maskMean_weighted hm (normalizedWeight C K s)
  have hvar := conditional_nrrg_variance (C := C) hk hm s
  have hscore : maskMean K m (nrrg C s) =
      ((m : ℝ) / K) * (∑ r : Fin K, normalizedWeight C K s r) := by
    rw [show (nrrg C s : Finset (Fin K) → ℝ) =
      (fun R => ∑ r ∈ R, normalizedWeight C K s r) from
      funext (nrrg_eq_sum_normalizedWeight (K := K) C s)]
    exact hmean
  rw [hscore] at hvar
  linarith

end NRRGProportionalCutoff
