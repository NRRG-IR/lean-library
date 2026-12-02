import NRRG.Calibration.Feasible.Benchmark.Equilibrium

/-! # Eventual Optimality -/

namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

theorem feasibleBenchmarkGrowingTwoWeight_pairwise {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D)
    (alpha beta : ℝ) {s t : ℝ} (hs : s < 1 / 2) (ht : t < 1 / 2) :
    Tendsto (fun n : ℕ => 6*(n : ℝ)*
      (feasibleBenchmarkTwoWeightRisk B (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta s -
       feasibleBenchmarkTwoWeightRisk B (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta t))
      atTop (𝓝 (feasibleRealSurplusRisk (beta*feasibleBenchmarkMeanFixedSurplus B a D) s -
        feasibleRealSurplusRisk (beta*feasibleBenchmarkMeanFixedSurplus B a D) t)) := by
  apply ((feasibleBenchmarkGrowingTwoWeight_refined B hB a D ha alpha beta hs).sub
    (feasibleBenchmarkGrowingTwoWeight_refined B hB a D ha alpha beta ht)).congr
  intro n
  ring

theorem feasibleBenchmarkGrowingTwoWeight_eventually_lt {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D)
    (alpha beta : ℝ) {s t : ℝ} (hs : s < 1 / 2) (ht : t < 1 / 2)
    (hlt : feasibleRealSurplusRisk (beta * feasibleBenchmarkMeanFixedSurplus B a D) s <
      feasibleRealSurplusRisk (beta * feasibleBenchmarkMeanFixedSurplus B a D) t) :
    ∀ᶠ n : ℕ in atTop,
      feasibleBenchmarkTwoWeightRisk B (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta s <
      feasibleBenchmarkTwoWeightRisk B (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta t :=
          by
  have h := feasibleBenchmarkGrowingTwoWeight_pairwise B hB a D ha alpha beta ht hs
  have hp := h.eventually (lt_mem_nhds (sub_pos.mpr hlt))
  filter_upwards [hp] with n hn
  change 0 < 6*(n : ℝ)*(feasibleBenchmarkTwoWeightRisk B
      (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta t -
    feasibleBenchmarkTwoWeightRisk B (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta s)
    at hn
  have hnon : 0 ≤ 6*(n : ℝ) := by positivity
  by_contra! hle
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hnon (sub_nonpos.mpr hle))) hn

theorem feasibleBenchmarkGrowingEquilibrium_eventually_strict {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D)
    (alpha : ℝ) {beta t : ℝ} (hb : 0 ≤ beta) (ht : t < 1 / 2)
    (hne : t ≠ feasibleCanonicalSurplusDegree (beta * feasibleBenchmarkMeanFixedSurplus B a D)) :
    ∀ᶠ n : ℕ in atTop,
      feasibleBenchmarkTwoWeightRisk B (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta
        (feasibleCanonicalSurplusDegree (beta*feasibleBenchmarkMeanFixedSurplus B a D)) <
      feasibleBenchmarkTwoWeightRisk B (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta t :=
          by
  have hd : 0 ≤ beta*feasibleBenchmarkMeanFixedSurplus B a D := by
    apply mul_nonneg hb
    unfold feasibleBenchmarkMeanFixedSurplus
    apply feasibleBenchmarkMean_nonneg
    intro q _
    positivity
  exact feasibleBenchmarkGrowingTwoWeight_eventually_lt B hB a D ha alpha beta
    (feasibleCanonicalSurplusDegree_spec hd).2.1 ht
    (feasibleBenchmarkGrowingEquilibrium_strictMin B a D hb ht hne)

end
end NRRGProportionalCutoff
