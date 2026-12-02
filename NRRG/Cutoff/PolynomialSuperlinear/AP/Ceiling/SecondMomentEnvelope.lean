import NRRG.Cutoff.PolynomialSuperlinear.AP.Ceiling.MomentTermTransfer
import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.CompactEnvelope

/-!
# AP second-moment envelope at the natural polynomial ceiling

This module combines the finite combinatorial second-moment bound with
both previously established real-power ceiling term transfers.
The feasibility assumptions are kept explicit: the cutoff must contain
all `C` relevant ranks and have at least four positions.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The finite AP second moment at a natural polynomial ceiling is bounded
by a capacity-only logarithmic envelope, with factored denominators. -/
theorem benchmarkAPSecondMoment_le_polynomial_ceil_envelope
    (C : ℕ) (p : ℝ) (hC : 0 < C) (hp : 0 ≤ p)
    (hCK : C ≤ Nat.ceil ((C : ℝ) ^ p))
    (hK : 4 ≤ Nat.ceil ((C : ℝ) ^ p)) :
    benchmarkAPSecondMoment C (Nat.ceil ((C : ℝ) ^ p)) ≤
      ((1 + Real.log 2 + p) * (1 + Real.log (C : ℝ))) /
          (2 * (C : ℝ) * (C : ℝ) ^ p) +
      30 * (C : ℝ) ^ 2 *
          (((1 + Real.log 2 + p) ^ 2 * (1 + Real.log (C : ℝ)) ^ 2) /
            ((C : ℝ) ^ p) ^ 2) := by
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hsingle := ap_polynomial_ceil_singleton_term_transfer
    (C : ℝ) p hCr hp
  have hquad := ap_polynomial_ceil_quadratic_term_transfer
    (C : ℝ) p hCr hp
  have hC2 : 0 ≤ 30 * (C : ℝ) ^ 2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hquad hC2
  have hbase := benchmarkAPSecondMoment_le_compact_cutoff
    C (Nat.ceil ((C : ℝ) ^ p)) hCK hC hK
  calc
    benchmarkAPSecondMoment C (Nat.ceil ((C : ℝ) ^ p)) ≤
        (1 + Real.log (Nat.ceil ((C : ℝ) ^ p) : ℝ)) /
            (2 * (C : ℝ) * (Nat.ceil ((C : ℝ) ^ p) : ℝ)) +
        (30 * (C : ℝ) ^ 2) *
            ((1 + Real.log (Nat.ceil ((C : ℝ) ^ p) : ℝ)) ^ 2 /
              (Nat.ceil ((C : ℝ) ^ p) : ℝ) ^ 2) := by
      convert hbase using 1; ring
    _ ≤ _ := add_le_add hsingle hscaled

end
end NRRGProportionalCutoff
