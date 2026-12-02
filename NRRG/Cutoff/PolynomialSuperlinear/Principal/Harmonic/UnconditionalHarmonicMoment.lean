import NRRG.Cutoff.PolynomialSuperlinear.Principal.Core.AveragedNumerator
import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.CanonicalMomentIdentification

/-!
# Exact unconditional principal second moment

The benchmark hit-count average of the squared NRRG score equals an explicit
combination of the diagonal rank energy and the squared harmonic sum.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Exact finite benchmark principal moment, without any remaining mask or
hit-count summation. -/
theorem benchmarkNRRGSecondMoment_harmonic (C K : ℕ) (s : ℝ)
    (hK : 2 ≤ K) (hCK : C ≤ K) :
    benchmarkNRRGSecondMoment C K s =
      (((C : ℝ) / (2 * (K : ℝ)) -
          ((C : ℝ) * ((C : ℝ) - 1)) /
            (3 * (K : ℝ) * ((K : ℝ) - 1))) *
          (∑ r : Fin K, (rank r ^ (-s)) ^ 2) +
        (((C : ℝ) * ((C : ℝ) - 1)) /
            (3 * (K : ℝ) * ((K : ℝ) - 1))) *
          (harmonic K s) ^ 2) /
        (harmonic C s) ^ 2 := by
  let Q : ℝ := ∑ r : Fin K, (rank r ^ (-s)) ^ 2
  let H : ℝ := (harmonic K s) ^ 2
  let D : ℝ := (harmonic C s) ^ 2
  let A : ℕ → ℝ := fun m =>
    (m : ℝ) / (K : ℝ) -
      ((m : ℝ) * ((m : ℝ) - 1)) / ((K : ℝ) * ((K : ℝ) - 1))
  let B : ℕ → ℝ := fun m =>
    ((m : ℝ) * ((m : ℝ) - 1)) / ((K : ℝ) * ((K : ℝ) - 1))
  have hconditional (m : ℕ) (hm : m ≤ C) :
      maskMean K m (fun R => (nrrg C s R) ^ 2) =
        (A m * Q + B m * H) / D := by
    simpa only [A, B, Q, H, D, Nat.min_eq_left hCK] using
      (maskMean_nrrg_sq_factorial_reduction C K m s (by omega) hK)
  have hsum :
      (∑ m : Fin (C + 1),
        maskMean K (m : ℕ) (fun R => (nrrg C s R) ^ 2)) =
      ∑ m ∈ Finset.range (C + 1), (A m * Q + B m * H) / D := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro m _
    exact hconditional (m : ℕ) (by
      have hlt : (m : ℕ) < C + 1 := m.isLt
      omega)
  unfold benchmarkNRRGSecondMoment
  rw [hsum, ← Finset.sum_div]
  have havg := principal_averaged_harmonic_numerator C K s hK
  change (∑ m ∈ Finset.range (C + 1),
      (A m * Q + B m * H)) / D / ((C : ℝ) + 1) = _
  have hrewrite :
      (∑ m ∈ Finset.range (C + 1), (A m * Q + B m * H)) /
          D / ((C : ℝ) + 1) =
      ((∑ m ∈ Finset.range (C + 1), (A m * Q + B m * H)) /
          ((C : ℝ) + 1)) / D := by ring
  rw [hrewrite]
  change (∑ m ∈ Finset.range (C + 1),
      (A m * Q + B m * H)) / ((C : ℝ) + 1) / D = _
  rw [show (∑ m ∈ Finset.range (C + 1),
      (A m * Q + B m * H)) / ((C : ℝ) + 1) =
      ((C : ℝ) / (2 * (K : ℝ)) -
        ((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (K : ℝ) * ((K : ℝ) - 1))) * Q +
      (((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (K : ℝ) * ((K : ℝ) - 1))) * H from havg]

end
end NRRGProportionalCutoff
