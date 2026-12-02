import NRRG.Calibration.Feasible.Benchmark.HeterogeneityGeometry

/-! Hierarchical calibration with a mean-preserving family of blocks.
The disintegration identity is an explicit hypothesis, not an axiom. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

def feasibleBenchmarkPartitionWithin {ι : Type*} (B : Finset ι)
    (P : ι → Finset ι) (a : ι → ℕ) (D : ℕ) : ℝ :=
  feasibleBenchmarkMean B (fun q => feasibleBenchmarkGrowingJensenGap (P q) a D)

def feasibleBenchmarkPartitionBetween {ι : Type*} (B : Finset ι)
    (P : ι → Finset ι) (a : ι → ℕ) (D : ℕ) : ℝ :=
  feasibleBenchmarkMean B (fun q => feasibleCanonicalSurplusGap
    (feasibleBenchmarkMeanFixedSurplus (P q) a D)
    (feasibleBenchmarkMeanFixedSurplus B a D))

def feasibleBenchmarkPartitionOptimalMSE {ι : Type*} (B : Finset ι)
    (P : ι → Finset ι) (a : ι → ℕ) (D n : ℕ) : ℝ :=
  feasibleBenchmarkMean B (fun q => feasibleBenchmarkOptimalMSE (P q) a D n)

theorem feasibleBenchmarkPartition_decomposition {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (P : ι → Finset ι) (a : ι → ℕ) (D : ℕ)
    (hP : ∀ f : ι → ℝ, feasibleBenchmarkMean B (fun q => feasibleBenchmarkMean (P q) f) =
        feasibleBenchmarkMean B f) :
    feasibleBenchmarkGrowingJensenGap B a D =
      feasibleBenchmarkPartitionWithin B P a D + feasibleBenchmarkPartitionBetween B P a D := by
  unfold feasibleBenchmarkPartitionWithin feasibleBenchmarkPartitionBetween
    feasibleBenchmarkGrowingJensenGap feasibleCanonicalSurplusGap
  rw [feasibleBenchmarkMean_sub, feasibleBenchmarkMean_sub, feasibleBenchmarkMean_sub,
    feasibleBenchmarkMean_const B hB, feasibleBenchmarkMean_mul, feasibleBenchmarkMean_sub,
    feasibleBenchmarkMean_const B hB]
  rw [hP]
  have hm : feasibleBenchmarkMean B (fun q => feasibleBenchmarkMeanFixedSurplus (P q) a D) =
      feasibleBenchmarkMeanFixedSurplus B a D := by
    unfold feasibleBenchmarkMeanFixedSurplus
    exact hP _
  rw [hm]
  ring

theorem feasibleBenchmarkPartitionWithin_tendsto {ι : Type*} (B : Finset ι)
    (P : ι → Finset ι) (a : ι → ℕ) (D : ℕ)
    (hne : ∀ q ∈ B, (P q).Nonempty) (hsub : ∀ q ∈ B, P q ⊆ B)
    (ha : ∀ q ∈ B, a q ≤ D)
    (hP : ∀ f : ι → ℝ, feasibleBenchmarkMean B (fun q => feasibleBenchmarkMean (P q) f) =
        feasibleBenchmarkMean B f) :
    Tendsto (fun n : ℕ => 6*(n : ℝ)*(feasibleBenchmarkPartitionOptimalMSE B P a D n -
      feasibleBenchmarkMean B (fun q => feasibleOptimalRisk (n+a q) (n+D))))
      atTop (𝓝 (feasibleBenchmarkPartitionWithin B P a D)) := by
  have hq : ∀ q ∈ B, Tendsto (fun n : ℕ => 6*(n : ℝ)*feasibleBenchmarkHeterogeneityCost (P q) a D n)
      atTop (𝓝 (feasibleBenchmarkGrowingJensenGap (P q) a D)) := by
    intro q hq
    exact feasibleBenchmarkHeterogeneityCost_tendsto (P q) (hne q hq) a D
      (fun t ht => ha t (hsub q hq ht))
  apply (feasibleBenchmarkMean_tendsto B hq).congr
  intro n
  rw [feasibleBenchmarkMean_mul]
  unfold feasibleBenchmarkHeterogeneityCost feasibleBenchmarkPartitionOptimalMSE
  rw [feasibleBenchmarkMean_sub, hP]

theorem feasibleBenchmarkPartitionBetween_tendsto {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (P : ι → Finset ι) (a : ι → ℕ) (D : ℕ)
    (hne : ∀ q ∈ B, (P q).Nonempty) (hsub : ∀ q ∈ B, P q ⊆ B)
    (ha : ∀ q ∈ B, a q ≤ D)
    (hP : ∀ f : ι → ℝ, feasibleBenchmarkMean B (fun q => feasibleBenchmarkMean (P q) f) =
        feasibleBenchmarkMean B f) :
    Tendsto (fun n : ℕ => 6*(n : ℝ)*(feasibleBenchmarkOptimalMSE B a D n -
      feasibleBenchmarkPartitionOptimalMSE B P a D n))
      atTop (𝓝 (feasibleBenchmarkPartitionBetween B P a D)) := by
  have h := (feasibleBenchmarkHeterogeneityCost_tendsto B hB a D ha).sub
    (feasibleBenchmarkPartitionWithin_tendsto B P a D hne hsub ha hP)
  rw [feasibleBenchmarkPartition_decomposition B hB P a D hP, add_sub_cancel_left] at h
  apply h.congr
  intro n
  unfold feasibleBenchmarkHeterogeneityCost
  ring

end
end NRRGProportionalCutoff
