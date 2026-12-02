import NRRG.Cutoff.PolynomialSuperlinear.AP.Ceiling.SecondMomentEnvelope

/-!
# Eventual feasibility of the polynomial ceiling cutoff

For every exponent `p ≥ 1`, capacities `C ≥ 4` satisfy both
combinatorial hypotheses of the finite AP second-moment envelope:
`C ≤ ⌈C^p⌉₊` and `4 ≤ ⌈C^p⌉₊`.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- At capacities at least four, the polynomial ceiling contains all
relevant ranks and meets the four-position threshold. -/
theorem ap_polynomial_ceil_feasible
    (C : ℕ) (p : ℝ) (hC : 4 ≤ C) (hp : 1 ≤ p) :
    C ≤ Nat.ceil ((C : ℝ) ^ p) ∧
      4 ≤ Nat.ceil ((C : ℝ) ^ p) := by
  have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show 1 ≤ C by omega)
  have hpow : (C : ℝ) ≤ (C : ℝ) ^ p := by
    calc
      (C : ℝ) = (C : ℝ) ^ (1 : ℝ) := by simp
      _ ≤ (C : ℝ) ^ p :=
        Real.rpow_le_rpow_of_exponent_le hCr hp
  have hceil : (C : ℝ) ≤ (Nat.ceil ((C : ℝ) ^ p) : ℝ) :=
    le_trans hpow (Nat.le_ceil ((C : ℝ) ^ p))
  have hCK : C ≤ Nat.ceil ((C : ℝ) ^ p) := by exact_mod_cast hceil
  exact ⟨hCK, le_trans hC hCK⟩

/-- The capacity-only AP second-moment envelope is unconditional for
`C ≥ 4` and superlinear polynomial cutoff exponent `p > 1`. -/
theorem benchmarkAPSecondMoment_le_polynomial_ceil_envelope_superlinear
    (C : ℕ) (p : ℝ) (hC : 4 ≤ C) (hp : 1 < p) :
    benchmarkAPSecondMoment C (Nat.ceil ((C : ℝ) ^ p)) ≤
      ((1 + Real.log 2 + p) * (1 + Real.log (C : ℝ))) /
          (2 * (C : ℝ) * (C : ℝ) ^ p) +
      30 * (C : ℝ) ^ 2 *
          (((1 + Real.log 2 + p) ^ 2 * (1 + Real.log (C : ℝ)) ^ 2) /
            ((C : ℝ) ^ p) ^ 2) := by
  obtain ⟨hCK, hK⟩ := ap_polynomial_ceil_feasible C p hC hp.le
  exact benchmarkAPSecondMoment_le_polynomial_ceil_envelope C p
    (by omega) (by linarith) hCK hK

end
end NRRGProportionalCutoff
