import NRRG.Calibration.Feasible.Surplus.APVariance
import NRRG.Calibration.Feasible.Benchmark.Optimality

/-! Collection I — IV.12A: exact finite benchmark residual decomposition. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

theorem feasibleBenchmarkMean_add {ι : Type*} (B : Finset ι) (f g : ι → ℝ) :
    feasibleBenchmarkMean B (fun q => f q + g q) =
      feasibleBenchmarkMean B f + feasibleBenchmarkMean B g := by
  unfold feasibleBenchmarkMean
  rw [Finset.sum_add_distrib, add_div]

theorem feasibleBenchmarkMoment_two {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (f : ι → ℝ) :
    feasibleBenchmarkMoment B f 2 =
      feasibleBenchmarkMean B (fun q => f q ^ 2) - feasibleBenchmarkMean B f ^ 2 := by
  let m := feasibleBenchmarkMean B f
  change feasibleBenchmarkMean B (fun q => (f q - m)^2) =
    feasibleBenchmarkMean B (fun q => f q ^ 2) - m^2
  calc
    _ = feasibleBenchmarkMean B (fun q => f q ^ 2 - (2*m)*f q + m^2) := by
      congr 1
      funext q
      ring
    _ = _ := by
      rw [feasibleBenchmarkMean_add, feasibleBenchmarkMean_sub,
        feasibleBenchmarkMean_mul, feasibleBenchmarkMean_const B hB]
      change feasibleBenchmarkMean B (fun q => f q ^ 2) - (2*m)*m + m^2 = _
      ring

def feasibleBenchmarkFullBias {ι : Type*} (B : Finset ι) (C : ι → ℕ) (K : ℕ) (s : ℝ) : ℝ :=
  feasibleBenchmarkMean B (fun q => feasibleFullResidualBias (C q) K s)

def feasibleBenchmarkFullMSE {ι : Type*} (B : Finset ι) (C : ι → ℕ) (K : ℕ) (s : ℝ) : ℝ :=
  feasibleBenchmarkMean B (fun q => feasibleFullMSE (C q) K s)

def feasibleBenchmarkWithinVariance {ι : Type*} (B : Finset ι) (C : ι → ℕ) (K : ℕ) (s : ℝ) : ℝ :=
  feasibleBenchmarkMean B (fun q => feasibleFullResidualVariance (C q) K s)

def feasibleBenchmarkBetweenBiasVariance {ι : Type*} (B : Finset ι)
    (C : ι → ℕ) (K : ℕ) (s : ℝ) : ℝ :=
  feasibleBenchmarkMoment B (fun q => feasibleFullResidualBias (C q) K s) 2

def feasibleBenchmarkFullVariance {ι : Type*} (B : Finset ι) (C : ι → ℕ) (K : ℕ) (s : ℝ) : ℝ :=
  feasibleBenchmarkFullMSE B C K s - feasibleBenchmarkFullBias B C K s ^ 2

theorem feasibleBenchmarkBetweenBiasVariance_nonneg {ι : Type*} (B : Finset ι)
    (C : ι → ℕ) (K : ℕ) (s : ℝ) :
    0 ≤ feasibleBenchmarkBetweenBiasVariance B C K s := by
  unfold feasibleBenchmarkBetweenBiasVariance feasibleBenchmarkMoment
  apply feasibleBenchmarkMean_nonneg
  intro q _
  positivity

theorem feasibleBenchmarkFullVariance_decomposition {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (C : ι → ℕ) (K : ℕ) (s : ℝ) :
    feasibleBenchmarkFullVariance B C K s =
      feasibleBenchmarkWithinVariance B C K s + feasibleBenchmarkBetweenBiasVariance B C K s := by
  unfold feasibleBenchmarkFullVariance feasibleBenchmarkFullMSE feasibleBenchmarkFullBias
    feasibleBenchmarkWithinVariance feasibleBenchmarkBetweenBiasVariance
  rw [feasibleBenchmarkMoment_two B hB]
  unfold feasibleFullResidualVariance
  rw [feasibleBenchmarkMean_sub]
  ring

theorem feasibleBenchmarkFullMSE_decomposition {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (C : ι → ℕ) (K : ℕ) (s : ℝ) :
    feasibleBenchmarkFullMSE B C K s =
      feasibleBenchmarkWithinVariance B C K s + feasibleBenchmarkBetweenBiasVariance B C K s +
        feasibleBenchmarkFullBias B C K s ^ 2 := by
  have h := feasibleBenchmarkFullVariance_decomposition B hB C K s
  unfold feasibleBenchmarkFullVariance at h
  linarith

theorem feasibleBenchmarkWithinVariance_le_full {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (C : ι → ℕ) (K : ℕ) (s : ℝ) :
    feasibleBenchmarkWithinVariance B C K s ≤ feasibleBenchmarkFullVariance B C K s := by
  rw [feasibleBenchmarkFullVariance_decomposition B hB]
  exact le_add_of_nonneg_right (feasibleBenchmarkBetweenBiasVariance_nonneg B C K s)

end
end NRRGProportionalCutoff
