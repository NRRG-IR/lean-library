import NRRG.Cutoff.PolynomialSuperlinear.AP.Support.Positivity

/-!
# Diagonal contributions to the AP support-class expansion

These finite identities prepare the exact evaluation of the one-rank class.
They do not yet claim an identity for the complete class weight W₁.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The zero-score error weight on a diagonal rank pair. -/
theorem rankErrorWeight_zero_diag {C K : ℕ} (r : Fin K) :
    rankErrorWeight C (fun _ => (0 : ℝ)) (r, r) =
      -(1 / ((C : ℝ) * rank r)) := by
  simp [rankErrorWeight, rank]

/-- The support of two diagonal pairs at the same rank is a singleton. -/
theorem apPairSupport_diag_diag {K : ℕ} (r : Fin K) :
    apPairSupport (r, r) (r, r) = ({r} : Finset (Fin K)) := by
  simp [apPairSupport]

/-- Such a pair contributes to support class one. -/
theorem apPairSupport_diag_diag_card {K : ℕ} (r : Fin K) :
    (apPairSupport (r, r) (r, r)).card = 1 := by
  rw [apPairSupport_diag_diag]
  simp

/-- Its rank-weight product is the square of the reciprocal rank factor. -/
theorem rankErrorWeight_zero_diag_square {C K : ℕ} (r : Fin K) :
    rankErrorWeight C (fun _ => (0 : ℝ)) (r, r) *
      rankErrorWeight C (fun _ => (0 : ℝ)) (r, r) =
        (1 / ((C : ℝ) * rank r)) ^ 2 := by
  rw [rankErrorWeight_zero_diag]
  ring

end
end NRRGProportionalCutoff
