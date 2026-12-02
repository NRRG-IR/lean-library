import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.GlobalSixEnvelope

/-!
# Multiplicity cancellation in the three-rank AP envelope

For a fixed middle rank `b` and largest rank `c`, the number of
possible smallest ranks `a < b` is `b`. This file isolates the
real-variable inequality which makes that multiplicity harmless:
`b / (b+1) ≤ 1`.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The multiplicity from the smallest rank cancels the reciprocal
factor at the middle rank, leaving a single reciprocal factor. -/
theorem apThreeRank_multiplicity_kernel_le (C b c : ℕ) (hC : 0 < C) :
    (b : ℝ) *
        (6 * (1 / ((C : ℝ) * ((b : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((c : ℝ) + 1)))) ≤
      6 * (1 / ((C : ℝ) ^ 2 * ((c : ℝ) + 1))) := by
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  calc
    (b : ℝ) *
        (6 * (1 / ((C : ℝ) * ((b : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((c : ℝ) + 1))))
        ≤ ((b : ℝ) + 1) *
            (6 * (1 / ((C : ℝ) * ((b : ℝ) + 1))) *
              (1 / ((C : ℝ) * ((c : ℝ) + 1)))) := by
            apply mul_le_mul_of_nonneg_right
            · linarith
            · positivity
    _ = 6 * (1 / ((C : ℝ) ^ 2 * ((c : ℝ) + 1))) := by
      field_simp

end
end NRRGProportionalCutoff
