import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.HarmonicNormalization

/-!
# Elementary finite harmonic bounds for the AP second-moment envelope

These results provide explicit finite comparisons without assuming a logarithmic
harmonic estimate. They are stepping stones, not the polynomial-cutoff
little-o theorem.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Each positive reciprocal rank is at most one. -/
theorem ap_rank_unit_reciprocal_le_one {K : ℕ} (r : Fin K) :
    1 / ((r.val : ℝ) + 1) ≤ 1 := by
  have h : (1 : ℝ) ≤ (r.val : ℝ) + 1 := by
    have h0 : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg _
    linarith
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (r.val : ℝ) + 1)).2 (by simp)

/-- The finite harmonic sum never exceeds the number of ranks. -/
theorem apCutoffHarmonic_le_card (K : ℕ) :
    apCutoffHarmonic K ≤ (K : ℝ) := by
  unfold apCutoffHarmonic
  calc
    (∑ r : Fin K, 1 / ((r.val : ℝ) + 1)) ≤
        ∑ _r : Fin K, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro r _
          exact ap_rank_unit_reciprocal_le_one r
    _ = (K : ℝ) := by simp

/-- The squared reciprocal-rank sum is bounded by the harmonic sum. -/
theorem apCutoffReciprocalSquares_le_harmonic (K : ℕ) :
    (∑ r : Fin K, (1 / ((r.val : ℝ) + 1)) ^ 2) ≤
      apCutoffHarmonic K := by
  unfold apCutoffHarmonic
  apply Finset.sum_le_sum
  intro r _
  have h0 : 0 ≤ (1 / ((r.val : ℝ) + 1)) := by positivity
  have h1 := ap_rank_unit_reciprocal_le_one r
  nlinarith

/-- The squared reciprocal-rank sum is at most the cutoff cardinality. -/
theorem apCutoffReciprocalSquares_le_card (K : ℕ) :
    (∑ r : Fin K, (1 / ((r.val : ℝ) + 1)) ^ 2) ≤ (K : ℝ) := by
  exact le_trans (apCutoffReciprocalSquares_le_harmonic K)
    (apCutoffHarmonic_le_card K)

end
end NRRGProportionalCutoff
