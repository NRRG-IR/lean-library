import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.UniformBound

/-!
# Unconditional benchmark AP second-moment bound

The benchmark samples `m` uniformly from `Fin (C + 1)` and then a
uniform subset of cardinality `m`. The conditional uniform harmonic
bound therefore passes to the unconditional benchmark average.

This bound is finite and valid without a polynomial cutoff assumption.
It is not sufficiently sharp by itself to prove the target little-o rate.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The AP second moment under the benchmark's two-stage sampling law. -/
def benchmarkAPSecondMoment (C K : ℕ) : ℝ :=
  (∑ m : Fin (C + 1), maskMean K m.val (fun R => (ap C R) ^ 2)) /
    ((C : ℝ) + 1)

/-- Uniform conditional bounds transfer to the benchmark average. -/
theorem benchmarkAPSecondMoment_le_uniform_harmonics {C K : ℕ}
    (hC : 0 < C) (hk : 1 < K) (hCK : C ≤ K) :
    benchmarkAPSecondMoment C K ≤
      (((C : ℝ) / K) ^ 2) *
          (∑ r : Fin K, 1 / rank r) ^ 2 +
        2 * ((C : ℝ) / K) *
          (∑ r : Fin K, (1 / rank r) ^ 2) := by
  let B : ℝ :=
    (((C : ℝ) / K) ^ 2) * (∑ r : Fin K, 1 / rank r) ^ 2 +
      2 * ((C : ℝ) / K) * (∑ r : Fin K, (1 / rank r) ^ 2)
  have hterm (m : Fin (C + 1)) :
      maskMean K m.val (fun R => (ap C R) ^ 2) ≤ B := by
    have hmC : m.val ≤ C := by omega
    exact conditional_ap_square_le_uniform_harmonics hC hk hmC hCK
  have hsum :
      (∑ m : Fin (C + 1), maskMean K m.val (fun R => (ap C R) ^ 2)) ≤
        (C + 1 : ℝ) * B := by
    calc
      _ ≤ ∑ _m : Fin (C + 1), B :=
        Finset.sum_le_sum (fun m _ => hterm m)
      _ = (C + 1 : ℝ) * B := by simp
  have hden : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  unfold benchmarkAPSecondMoment
  calc
    _ ≤ (((C : ℝ) + 1) * B) / ((C : ℝ) + 1) :=
      div_le_div_of_nonneg_right hsum (le_of_lt hden)
    _ = B := by field_simp

end
end NRRGProportionalCutoff
