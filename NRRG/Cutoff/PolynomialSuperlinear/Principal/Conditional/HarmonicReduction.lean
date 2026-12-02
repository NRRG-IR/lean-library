import NRRG.Cutoff.PolynomialSuperlinear.Principal.Conditional.Split

/-!
# Harmonic reduction of the conditional principal second moment

The pair-inclusion decomposition reduces to a diagonal sum of squared
rank weights and the square of the full harmonic sum.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The diagonal correction in a double sum collapses to one sum. -/
theorem diagonal_pair_sum {K : ℕ} (w : Fin K → ℝ) (a : ℝ) :
    (∑ r : Fin K, ∑ t : Fin K,
      (if r = t then a else 0) * (w r * w t)) =
      a * ∑ r : Fin K, (w r) ^ 2 := by
  classical
  calc
    (∑ r : Fin K, ∑ t : Fin K,
        (if r = t then a else 0) * (w r * w t)) =
        ∑ r : Fin K, a * (w r * w r) := by
          apply Finset.sum_congr rfl
          intro r _
          simp [ite_mul]
    _ = ∑ r : Fin K, a * (w r) ^ 2 := by
          apply Finset.sum_congr rfl
          intro r _
          rw [pow_two]
    _ = a * ∑ r : Fin K, (w r) ^ 2 := by
          rw [Finset.mul_sum]

/-- The constant pair contribution is the square of the full sum. -/
theorem constant_pair_sum {K : ℕ} (w : Fin K → ℝ) (b : ℝ) :
    (∑ r : Fin K, ∑ t : Fin K, b * (w r * w t)) =
      b * (∑ r : Fin K, w r) ^ 2 := by
  calc
    _ = ∑ r : Fin K, (b * w r) * (∑ t : Fin K, w t) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = (∑ r : Fin K, b * w r) * (∑ t : Fin K, w t) := by
      rw [Finset.sum_mul]
    _ = (b * (∑ r : Fin K, w r)) * (∑ t : Fin K, w t) := by
      rw [← Finset.mul_sum]
    _ = b * (∑ r : Fin K, w r) ^ 2 := by
      rw [pow_two]
      ring

/-- Conditional NRRG moment as diagonal and full-square contributions. -/
theorem maskMean_nrrg_sq_harmonic_reduction (C K m : ℕ) (s : ℝ)
    (hm : m ≤ K) :
    maskMean K m (fun R => (nrrg C s R) ^ 2) =
      (((m : ℝ) / K - (m.choose 2 : ℝ) / (K.choose 2 : ℝ)) *
          (∑ r : Fin K, (rank r ^ (-s)) ^ 2) +
        ((m.choose 2 : ℝ) / (K.choose 2 : ℝ)) *
          (harmonic K s) ^ 2) /
        (harmonic (min C K) s) ^ 2 := by
  rw [maskMean_nrrg_sq_pair_split C K m s hm]
  congr 1
  let a : ℝ := (m : ℝ) / K - (m.choose 2 : ℝ) / (K.choose 2 : ℝ)
  let b : ℝ := (m.choose 2 : ℝ) / (K.choose 2 : ℝ)
  change (∑ r : Fin K, ∑ t : Fin K,
    ((if r = t then a else 0) + b) *
      (rank r ^ (-s) * rank t ^ (-s))) =
    a * (∑ r : Fin K, (rank r ^ (-s)) ^ 2) +
      b * (harmonic K s) ^ 2
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [diagonal_pair_sum, constant_pair_sum]
  rfl

end
end NRRGProportionalCutoff
