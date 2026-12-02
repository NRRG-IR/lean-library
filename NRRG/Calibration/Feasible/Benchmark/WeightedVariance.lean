import NRRG.Calibration.Feasible.Benchmark.Variance

/-! Collection I — IV.12B.1: weighted benchmark residual geometry. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

def feasibleBenchmarkTwoWeightRisk {ι : Type*} (B : Finset ι)
    (C : ι → ℕ) (K : ℕ) (a b s : ℝ) : ℝ :=
  feasibleBenchmarkWithinVariance B C K s +
    a * feasibleBenchmarkBetweenBiasVariance B C K s +
    b * feasibleBenchmarkFullBias B C K s ^ 2

def feasibleBenchmarkLocalWeightedRisk {ι : Type*} (B : Finset ι)
    (C : ι → ℕ) (K : ℕ) (w s : ℝ) : ℝ :=
  feasibleBenchmarkMean B (fun q => feasibleFullWeightedRisk (C q) K w s)

def feasibleBenchmarkGlobalWeightedRisk {ι : Type*} (B : Finset ι)
    (C : ι → ℕ) (K : ℕ) (w s : ℝ) : ℝ :=
  feasibleBenchmarkFullVariance B C K s + w * feasibleBenchmarkFullBias B C K s ^ 2

theorem feasibleBenchmarkLocalWeightedRisk_eq {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (C : ι → ℕ) (K : ℕ) (w s : ℝ) :
    feasibleBenchmarkLocalWeightedRisk B C K w s =
      feasibleBenchmarkTwoWeightRisk B C K w w s := by
  unfold feasibleBenchmarkLocalWeightedRisk feasibleFullWeightedRisk
    feasibleBenchmarkTwoWeightRisk feasibleBenchmarkWithinVariance
    feasibleBenchmarkBetweenBiasVariance feasibleBenchmarkFullBias
  rw [feasibleBenchmarkMean_add, feasibleBenchmarkMean_mul,
    feasibleBenchmarkMoment_two B hB]
  ring

theorem feasibleBenchmarkGlobalWeightedRisk_eq {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (C : ι → ℕ) (K : ℕ) (w s : ℝ) :
    feasibleBenchmarkGlobalWeightedRisk B C K w s =
      feasibleBenchmarkTwoWeightRisk B C K 1 w s := by
  unfold feasibleBenchmarkGlobalWeightedRisk feasibleBenchmarkTwoWeightRisk
  rw [feasibleBenchmarkFullVariance_decomposition B hB, one_mul]

theorem feasibleBenchmarkWeightedRisk_gap {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (C : ι → ℕ) (K : ℕ) (w s : ℝ) :
    feasibleBenchmarkLocalWeightedRisk B C K w s -
      feasibleBenchmarkGlobalWeightedRisk B C K w s =
      (w-1) * feasibleBenchmarkBetweenBiasVariance B C K s := by
  rw [feasibleBenchmarkLocalWeightedRisk_eq B hB,
    feasibleBenchmarkGlobalWeightedRisk_eq B hB]
  unfold feasibleBenchmarkTwoWeightRisk
  ring

theorem feasibleBenchmarkTwoWeightRisk_one {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (C : ι → ℕ) (K : ℕ) (s : ℝ) :
    feasibleBenchmarkTwoWeightRisk B C K 1 1 s = feasibleBenchmarkFullMSE B C K s := by
  unfold feasibleBenchmarkTwoWeightRisk
  rw [one_mul, one_mul]
  exact (feasibleBenchmarkFullMSE_decomposition B hB C K s).symm

theorem feasibleBenchmarkLocalWeightedRisk_le_global {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (C : ι → ℕ) (K : ℕ) {w : ℝ} (hw : w ≤ 1) (s : ℝ) :
    feasibleBenchmarkLocalWeightedRisk B C K w s ≤
      feasibleBenchmarkGlobalWeightedRisk B C K w s := by
  apply sub_nonpos.mp
  rw [feasibleBenchmarkWeightedRisk_gap B hB]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw)
    (feasibleBenchmarkBetweenBiasVariance_nonneg B C K s)

theorem feasibleBenchmarkGlobalWeightedRisk_le_local {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (C : ι → ℕ) (K : ℕ) {w : ℝ} (hw : 1 ≤ w) (s : ℝ) :
    feasibleBenchmarkGlobalWeightedRisk B C K w s ≤
      feasibleBenchmarkLocalWeightedRisk B C K w s := by
  apply sub_nonneg.mp
  rw [feasibleBenchmarkWeightedRisk_gap B hB]
  exact mul_nonneg (sub_nonneg.mpr hw)
    (feasibleBenchmarkBetweenBiasVariance_nonneg B C K s)

theorem feasibleBenchmarkWeightedRisk_eq_iff {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (C : ι → ℕ) (K : ℕ) (w s : ℝ) :
    feasibleBenchmarkLocalWeightedRisk B C K w s =
      feasibleBenchmarkGlobalWeightedRisk B C K w s ↔
      w = 1 ∨ feasibleBenchmarkBetweenBiasVariance B C K s = 0 := by
  rw [← sub_eq_zero, feasibleBenchmarkWeightedRisk_gap B hB, mul_eq_zero, sub_eq_zero]

end
end NRRGProportionalCutoff
