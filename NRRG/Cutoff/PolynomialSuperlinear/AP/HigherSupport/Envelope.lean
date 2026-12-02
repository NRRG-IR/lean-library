import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.SharpCoefficient
import NRRG.Cutoff.PolynomialSuperlinear.AP.Support.Positivity

/-!
# Universal finite envelope for AP support classes

The three- and four-rank classes are bounded by the full, unrestricted
square of the sum of the nonpositive ordered-pair error weights.
This avoids enumerating all three- and four-point configurations.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Every support class is dominated by the unrestricted pair-product sum. -/
theorem apSupportClassWeight_le_unrestricted (C K d : ℕ) :
    apSupportClassWeight C K d ≤
      ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
        rankErrorWeight C (fun _ => (0 : ℝ)) p *
          rankErrorWeight C (fun _ => (0 : ℝ)) q := by
  classical
  unfold apSupportClassWeight
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro q _
  split_ifs
  · exact le_refl _
  · exact rankErrorWeight_zero_mul_nonneg p q

/-- The unrestricted double sum is exactly a square. -/
theorem apUnrestrictedWeightSum_square (C K : ℕ) :
    (∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
      rankErrorWeight C (fun _ => (0 : ℝ)) p *
        rankErrorWeight C (fun _ => (0 : ℝ)) q) =
      (∑ p : Fin K × Fin K,
        rankErrorWeight C (fun _ => (0 : ℝ)) p) ^ 2 := by
  calc
    _ = (∑ p : Fin K × Fin K,
          rankErrorWeight C (fun _ => (0 : ℝ)) p) *
        (∑ q : Fin K × Fin K,
          rankErrorWeight C (fun _ => (0 : ℝ)) q) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
    _ = _ := by ring

/-- A single envelope simultaneously controls support sizes three and four
(and indeed every support size). -/
theorem apSupportClassWeight_le_weightSquare (C K d : ℕ) :
    apSupportClassWeight C K d ≤
      (∑ p : Fin K × Fin K,
        rankErrorWeight C (fun _ => (0 : ℝ)) p) ^ 2 := by
  calc
    apSupportClassWeight C K d ≤
        ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
          rankErrorWeight C (fun _ => (0 : ℝ)) p *
            rankErrorWeight C (fun _ => (0 : ℝ)) q :=
      apSupportClassWeight_le_unrestricted C K d
    _ = _ := apUnrestrictedWeightSum_square C K

end
end NRRGProportionalCutoff
