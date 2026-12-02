import NRRG.Cutoff.PolynomialSuperlinear.Principal.Coefficients.BinomialFactorialBridge

/-!
# Exact hit-count average of the principal harmonic numerator

The conditional second-moment numerator is affine in the single-rank and
ordered-pair inclusion probabilities. Averaging the two coefficients gives
an exact deterministic harmonic numerator, before handling its common
normalizing denominator.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The hit-count average of the conditional harmonic numerator is an
explicit linear combination of the diagonal and full-pair harmonic sums. -/
theorem principal_averaged_harmonic_numerator (C K : ℕ) (s : ℝ)
    (hK : 2 ≤ K) :
    (∑ m ∈ Finset.range (C + 1),
      (((m : ℝ) / (K : ℝ) -
          ((m : ℝ) * ((m : ℝ) - 1)) /
            ((K : ℝ) * ((K : ℝ) - 1))) *
          (∑ r : Fin K, (rank r ^ (-s)) ^ 2) +
        (((m : ℝ) * ((m : ℝ) - 1)) /
            ((K : ℝ) * ((K : ℝ) - 1))) *
          (harmonic K s) ^ 2)) / ((C : ℝ) + 1) =
      ((C : ℝ) / (2 * (K : ℝ)) -
          ((C : ℝ) * ((C : ℝ) - 1)) /
            (3 * (K : ℝ) * ((K : ℝ) - 1))) *
          (∑ r : Fin K, (rank r ^ (-s)) ^ 2) +
        (((C : ℝ) * ((C : ℝ) - 1)) /
            (3 * (K : ℝ) * ((K : ℝ) - 1))) *
          (harmonic K s) ^ 2 := by
  let A : ℕ → ℝ := fun m =>
    (m : ℝ) / (K : ℝ) -
      ((m : ℝ) * ((m : ℝ) - 1)) / ((K : ℝ) * ((K : ℝ) - 1))
  let B : ℕ → ℝ := fun m =>
    ((m : ℝ) * ((m : ℝ) - 1)) / ((K : ℝ) * ((K : ℝ) - 1))
  let Q : ℝ := ∑ r : Fin K, (rank r ^ (-s)) ^ 2
  let H : ℝ := (harmonic K s) ^ 2
  have hA : (∑ m ∈ Finset.range (C + 1), A m) / ((C : ℝ) + 1) =
      (C : ℝ) / (2 * (K : ℝ)) -
        ((C : ℝ) * ((C : ℝ) - 1)) /
          (3 * (K : ℝ) * ((K : ℝ) - 1)) :=
    hitCount_average_diagonal_correction C K hK
  have hB : (∑ m ∈ Finset.range (C + 1), B m) / ((C : ℝ) + 1) =
      ((C : ℝ) * ((C : ℝ) - 1)) /
        (3 * (K : ℝ) * ((K : ℝ) - 1)) :=
    hitCount_average_pair_coefficient C K hK
  change (∑ m ∈ Finset.range (C + 1), (A m * Q + B m * H)) /
      ((C : ℝ) + 1) = _
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  calc
    ((∑ m ∈ Finset.range (C + 1), A m) * Q +
        (∑ m ∈ Finset.range (C + 1), B m) * H) / ((C : ℝ) + 1) =
        ((∑ m ∈ Finset.range (C + 1), A m) / ((C : ℝ) + 1)) * Q +
        ((∑ m ∈ Finset.range (C + 1), B m) / ((C : ℝ) + 1)) * H := by ring
    _ = _ := by rw [hA, hB]

end
end NRRGProportionalCutoff
