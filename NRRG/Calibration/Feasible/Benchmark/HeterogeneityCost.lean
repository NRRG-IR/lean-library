import NRRG.Calibration.Feasible.Benchmark.OptimalValue

/-! Actual finite-benchmark cost of shared reciprocal-degree calibration. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

def feasibleBenchmarkGrowingJensenGap {ι : Type*} (B : Finset ι)
    (a : ι → ℕ) (D : ℕ) : ℝ :=
  feasibleBenchmarkMean B (fun q => feasibleCanonicalSurplusGain ((D-a q : ℕ) : ℝ)) -
    feasibleCanonicalSurplusGain (feasibleBenchmarkMeanFixedSurplus B a D)

def feasibleBenchmarkHeterogeneityCost {ι : Type*} (B : Finset ι)
    (a : ι → ℕ) (D n : ℕ) : ℝ :=
  feasibleBenchmarkOptimalMSE B a D n -
    feasibleBenchmarkMean B (fun q => feasibleOptimalRisk (n+a q) (n+D))

theorem feasibleBenchmarkHeterogeneityCost_nonneg {ι : Type*} (B : Finset ι)
    (a : ι → ℕ) (D n : ℕ) : 0 ≤ feasibleBenchmarkHeterogeneityCost B a D n := by
  unfold feasibleBenchmarkHeterogeneityCost
  apply sub_nonneg.mpr
  unfold feasibleBenchmarkOptimalMSE
  apply le_csInf (Set.range_nonempty _)
  rintro x ⟨t,rfl⟩
  unfold feasibleBenchmarkFullMSE feasibleBenchmarkGrowingCapacity
  apply feasibleBenchmarkMean_mono
  intro q _
  unfold feasibleOptimalRisk
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro y ⟨v,rfl⟩
    exact feasibleFullMSE_nonneg_global _ _ _
  · exact ⟨t,rfl⟩

theorem feasibleBenchmarkShiftedOptimalValue_tendsto (a d : ℕ) :
    Tendsto (fun n : ℕ => 6*(n : ℝ)*
      (feasibleOptimalRisk (n+a) (n+a+d) - feasibleFullMSE (n+a) (n+a+d) 0))
      atTop (𝓝 (-feasibleCanonicalSurplusGain (d : ℝ))) := by
  obtain ⟨hu,hu',he⟩ := feasibleCanonicalSurplusDegree_spec (show 0 ≤ (d : ℝ) by positivity)
  have h := feasibleFullMSE_surplusOptimalValue_tendsto d hu hu'
    ((feasibleSurplusBalance_degree (d : ℝ) hu').mp he)
  have h' : Tendsto (fun C : ℕ => (C : ℝ)*
      (6*(feasibleOptimalRisk C (C+d)-feasibleFullMSE C (C+d) 0)))
      atTop (𝓝 (-feasibleCanonicalSurplusGain (d : ℝ))) := by
    rw [feasibleCanonicalSurplusGain, feasibleSurplusImprovement, neg_neg,
      feasibleRealSurplusRisk_nat]
    apply h.congr
    intro C
    ring
  apply (feasibleBenchmarkShift_scaled a h').congr
  intro n
  ring

theorem feasibleBenchmarkHeterogeneityCost_tendsto {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D) :
    Tendsto (fun n : ℕ => 6*(n : ℝ)*feasibleBenchmarkHeterogeneityCost B a D n)
      atTop (𝓝 (feasibleBenchmarkGrowingJensenGap B a D)) := by
  have hq : ∀ q ∈ B, Tendsto (fun n : ℕ => 6*(n : ℝ)*
      (feasibleOptimalRisk (n+a q) (n+D)-feasibleFullMSE (n+a q) (n+D) 0))
      atTop (𝓝 (-feasibleCanonicalSurplusGain ((D-a q : ℕ) : ℝ))) := by
    intro q hmem
    have he : ∀ n : ℕ, n+a q+(D-a q) = n+D := by
      intro n
      have := ha q hmem
      omega
    simpa only [he] using feasibleBenchmarkShiftedOptimalValue_tendsto (a q) (D-a q)
  have hm := feasibleBenchmarkMean_tendsto B hq
  have hb := feasibleBenchmarkGrowingOptimalValue_tendsto B hB a D ha
  have hh := hb.sub hm
  have hneg : feasibleBenchmarkMean B (fun q => -feasibleCanonicalSurplusGain ((D-a q : ℕ) : ℝ)) =
      -feasibleBenchmarkMean B (fun q => feasibleCanonicalSurplusGain ((D-a q : ℕ) : ℝ)) := by
    simpa only [neg_one_mul] using
      feasibleBenchmarkMean_mul B (-1) (fun q => feasibleCanonicalSurplusGain ((D-a q : ℕ) : ℝ))
  rw [hneg] at hh
  have hlim : feasibleRealSurplusRisk (feasibleBenchmarkMeanFixedSurplus B a D)
      (feasibleCanonicalSurplusDegree (feasibleBenchmarkMeanFixedSurplus B a D)) -
      -feasibleBenchmarkMean B (fun q => feasibleCanonicalSurplusGain ((D-a q : ℕ) : ℝ)) =
      feasibleBenchmarkGrowingJensenGap B a D := by
    unfold feasibleBenchmarkGrowingJensenGap
    rw [show feasibleCanonicalSurplusGain (feasibleBenchmarkMeanFixedSurplus B a D) =
      -feasibleRealSurplusRisk (feasibleBenchmarkMeanFixedSurplus B a D)
        (feasibleCanonicalSurplusDegree (feasibleBenchmarkMeanFixedSurplus B a D)) from rfl]
    ring
  rw [hlim] at hh
  apply hh.congr
  intro n
  rw [feasibleBenchmarkMean_mul, feasibleBenchmarkMean_sub]
  unfold feasibleBenchmarkHeterogeneityCost feasibleBenchmarkFullMSE
      feasibleBenchmarkGrowingCapacity
  ring

end
end NRRGProportionalCutoff
