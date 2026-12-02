import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.WeightIdentification
import NRRG.Cutoff.PolynomialSuperlinear.AP.Ceiling.Feasibility
import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.BenchmarkBound

/-!
# Exact identification of the benchmark hit-count weights

The benchmark samples m uniformly in {0,...,C}.  The weighted mixture
sums over {0,...,K}; weights outside the benchmark range are zero.
For C ≤ K these are the same finite average.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The actual benchmark hit-count distribution, extended by zero. -/
def benchmarkHitCountWeights (C m : ℕ) : ℝ :=
  if m ≤ C then 1 / ((C : ℝ) + 1) else 0

theorem benchmarkHitCountWeights_nonneg (C m : ℕ) :
    0 ≤ benchmarkHitCountWeights C m := by
  unfold benchmarkHitCountWeights
  split_ifs <;> positivity

/-- Exact finite disintegration, for any real-valued conditional statistic. -/
theorem benchmarkHitCountWeights_sum (C K : ℕ) (hCK : C ≤ K)
    (f : ℕ → ℝ) :
    (∑ m ∈ Finset.range (K + 1), benchmarkHitCountWeights C m * f m) =
      (∑ m : Fin (C + 1), f m.val) / ((C : ℝ) + 1) := by
  have hsplit : K + 1 = (C + 1) + (K - C) := by omega
  rw [hsplit, Finset.sum_range_add]
  have htail :
      (∑ i ∈ Finset.range (K - C),
        benchmarkHitCountWeights C (C + 1 + i) * f (C + 1 + i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [benchmarkHitCountWeights, show ¬ C + 1 + i ≤ C by omega]
  rw [htail, add_zero]
  have hhead :
      (∑ i ∈ Finset.range (C + 1), benchmarkHitCountWeights C i * f i) =
        (∑ i ∈ Finset.range (C + 1), f i) / ((C : ℝ) + 1) := by
    simp_rw [benchmarkHitCountWeights]
    have hrewrite :
        (∑ i ∈ Finset.range (C + 1),
          (if i ≤ C then 1 / ((C : ℝ) + 1) else 0) * f i) =
        ∑ i ∈ Finset.range (C + 1), f i / ((C : ℝ) + 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hic : i ≤ C := by simp only [Finset.mem_range] at hi; omega
      simp [hic, div_eq_mul_inv, mul_comm]
    rw [hrewrite, ← Finset.sum_div]
  rw [hhead]
  congr 1
  exact (Fin.sum_univ_eq_sum_range f (C + 1)).symm

/-- Exact identification with the source benchmark AP second moment. -/
theorem benchmarkHitCountWeights_AP_identification (C K : ℕ)
    (hCK : C ≤ K) :
    hitCountMixture C K 0 (benchmarkHitCountWeights C)
      (fun m => maskMean K m (fun R => (ap C R) ^ 2)) =
      benchmarkAPSecondMoment C K := by
  unfold hitCountMixture benchmarkAPSecondMoment
  exact benchmarkHitCountWeights_sum C K hCK _

/-- Polynomial-cutoff AP identification holds for all sufficiently large C. -/
theorem polynomial_benchmarkHitCountWeights_AP_identification
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    ∀ᶠ C : ℕ in Filter.atTop,
      (C : ℝ) ^ (p - 1 / p) *
        hitCountMixture C (Nat.ceil ((C : ℝ) ^ p)) (s C)
          (benchmarkHitCountWeights C)
          (fun m => maskMean (Nat.ceil ((C : ℝ) ^ p)) m
            (fun R => (ap C R) ^ 2)) =
      polynomialNormalizedAPMoment p C := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with C hC
  have hCK := (ap_polynomial_ceil_feasible C p hC (le_of_lt hp)).1
  unfold polynomialNormalizedAPMoment
  rw [hitCountMixture_exponent_irrelevant]
  rw [benchmarkHitCountWeights_AP_identification C _ hCK]

end
end NRRGProportionalCutoff
