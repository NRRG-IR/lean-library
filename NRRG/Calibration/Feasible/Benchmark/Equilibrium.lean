import NRRG.Calibration.Feasible.Benchmark.RefinedAggregation

/-! # Equilibrium -/

namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

-- Fixed offsets a and common cutoff offset D; surplus is D-a(q).
def feasibleBenchmarkGrowingCapacity {ι : Type*} (a : ι → ℕ) (n : ℕ) : ι → ℕ :=
  fun q => n + a q

def feasibleBenchmarkMeanFixedSurplus {ι : Type*} (B : Finset ι) (a : ι → ℕ) (D : ℕ) : ℝ :=
  feasibleBenchmarkMean B (fun q => ((D-a q : ℕ) : ℝ))

theorem feasibleBenchmarkGrowingBias_limit {ι : Type*} (B : Finset ι)
    (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D) {s : ℝ} (hs : s < 1) :
    ∀ q ∈ B, Tendsto (fun n : ℕ => feasibleFullResidualBias (n+a q) (n+D) s)
      atTop (𝓝 (1/6 : ℝ)) := by
  intro q hq
  have he : ∀ n : ℕ, n+a q+(D-a q) = n+D := by
    intro n
    have := ha q hq
    omega
  have h := (feasibleFullResidualBias_surplus_limit (D-a q) hs).comp
    (feasibleBenchmarkShift_tendsto (a q))
  apply h.congr
  intro n
  change feasibleFullResidualBias (n+a q) (n+a q+(D-a q)) s = _
  rw [he]

theorem feasibleBenchmarkGrowingBias_difference {ι : Type*} (B : Finset ι)
    (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D) {s : ℝ} (hs : s < 1) :
    ∀ q ∈ B, Tendsto (fun n : ℕ => (n : ℝ) *
      (feasibleFullResidualBias (n+a q) (n+D) s - feasibleFullResidualBias (n+a q) (n+D) 0))
      atTop (𝓝 (-((D-a q : ℕ) : ℝ)*s/2)) := by
  intro q hq
  have he : ∀ n : ℕ, n+a q+(D-a q) = n+D := by
    intro n
    have := ha q hq
    omega
  have h := feasibleFullResidualBias_surplus_scaled_difference (D-a q) hs
      (by norm_num : (0 : ℝ) < 1)
  rw [sub_zero] at h
  apply (feasibleBenchmarkShift_scaled (a q) h).congr
  intro n
  simp only [he]

theorem feasibleBenchmarkGrowingWithin_refined {ι : Type*} (B : Finset ι) (hB : B.Nonempty)
    (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D) {s : ℝ} (hs : s < 1 / 2) :
    Tendsto (fun n : ℕ => 6*(n : ℝ)*(feasibleBenchmarkWithinVariance B
        (feasibleBenchmarkGrowingCapacity a n) (n+D) s -
      feasibleBenchmarkWithinVariance B (feasibleBenchmarkGrowingCapacity a n) (n+D) 0))
      atTop (𝓝 (feasibleRefinedRisk s)) := by
  have hq : ∀ q ∈ B, Tendsto (fun n : ℕ => 6*(n : ℝ)*
      (feasibleFullResidualVariance (n+a q) (n+D) s - feasibleFullResidualVariance (n+a q) (n+D) 0))
      atTop (𝓝 (feasibleRefinedRisk s)) := by
    intro q hq
    have he : ∀ n : ℕ, n+a q+(D-a q) = n+D := by
      intro n
      have := ha q hq
      omega
    have h : Tendsto (fun n : ℕ => (n : ℝ)*(6*(feasibleFullResidualVariance n (n+(D-a q)) s -
        feasibleFullResidualVariance n (n+(D-a q)) 0))) atTop (𝓝 (feasibleRefinedRisk s)) := by
      apply (feasibleFullResidualVariance_surplus_refined_zero (D-a q) hs).congr
      intro n
      ring
    apply (feasibleBenchmarkShift_scaled (a q) h).congr
    intro n
    simp only [he]
    ring
  have h := feasibleBenchmarkMean_tendsto B hq
  rw [feasibleBenchmarkMean_const B hB] at h
  apply h.congr
  intro n
  unfold feasibleBenchmarkWithinVariance feasibleBenchmarkGrowingCapacity
  rw [feasibleBenchmarkMean_mul, feasibleBenchmarkMean_sub]

theorem feasibleBenchmarkGrowingBetween_refined {ι : Type*} (B : Finset ι) (hB : B.Nonempty)
    (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D) {s : ℝ} (hs : s < 1) :
    Tendsto (fun n : ℕ => 6*(n : ℝ)*(feasibleBenchmarkBetweenBiasVariance B
        (feasibleBenchmarkGrowingCapacity a n) (n+D) s -
      feasibleBenchmarkBetweenBiasVariance B (feasibleBenchmarkGrowingCapacity a n) (n+D) 0)) atTop
          (𝓝 0) := by
  have h := feasibleBenchmarkMoment_two_refined B hB
    (feasibleBenchmarkGrowingBias_limit B a D ha hs)
    (feasibleBenchmarkGrowingBias_limit B a D ha (by norm_num : (0 : ℝ) < 1))
    (feasibleBenchmarkGrowingBias_difference B a D ha hs)
  have hh := h.const_mul (6 : ℝ)
  rw [mul_zero] at hh
  apply hh.congr
  intro n
  unfold feasibleBenchmarkBetweenBiasVariance feasibleBenchmarkGrowingCapacity
  ring

theorem feasibleBenchmarkGrowingBiasSquare_refined {ι : Type*} (B : Finset ι) (hB : B.Nonempty)
    (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D) {s : ℝ} (hs : s < 1) :
    Tendsto (fun n : ℕ => 6*(n : ℝ)*(feasibleBenchmarkFullBias B
        (feasibleBenchmarkGrowingCapacity a n) (n+D) s ^ 2 -
      feasibleBenchmarkFullBias B (feasibleBenchmarkGrowingCapacity a n) (n+D) 0 ^ 2))
      atTop (𝓝 (-feasibleBenchmarkMeanFixedSurplus B a D*s)) := by
  have hf := feasibleBenchmarkMean_tendsto B (feasibleBenchmarkGrowingBias_limit B a D ha hs)
  have hg := feasibleBenchmarkMean_tendsto B (feasibleBenchmarkGrowingBias_limit B a D ha
      (by norm_num : (0 : ℝ) < 1))
  rw [feasibleBenchmarkMean_const B hB] at hf hg
  have hd := feasibleBenchmarkMean_tendsto B (feasibleBenchmarkGrowingBias_difference B a D ha hs)
  have hh := (hd.mul (hf.add hg)).const_mul (6 : ℝ)
  have he : (fun q => -((D-a q : ℕ) : ℝ)*s/2) = (fun q => (-s/2)*((D-a q : ℕ) : ℝ)) := by
    funext q
    ring
  rw [he, feasibleBenchmarkMean_mul] at hh
  have hl : 6*((-s/2)*feasibleBenchmarkMean B (fun q => ((D-a q : ℕ) : ℝ))*(1/6+1/6)) =
      -feasibleBenchmarkMeanFixedSurplus B a D*s := by
    unfold feasibleBenchmarkMeanFixedSurplus
    ring
  rw [hl] at hh
  apply hh.congr
  intro n
  unfold feasibleBenchmarkFullBias feasibleBenchmarkGrowingCapacity
  rw [feasibleBenchmarkMean_mul, feasibleBenchmarkMean_sub]
  ring

theorem feasibleBenchmarkGrowingTwoWeight_refined {ι : Type*} (B : Finset ι) (hB : B.Nonempty)
    (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D) (alpha beta : ℝ) {s : ℝ} (hs : s < 1 / 2) :
    Tendsto (fun n : ℕ => 6*(n : ℝ)*(feasibleBenchmarkTwoWeightRisk B
        (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta s -
      feasibleBenchmarkTwoWeightRisk B (feasibleBenchmarkGrowingCapacity a n) (n+D) alpha beta 0))
      atTop (𝓝 (feasibleRealSurplusRisk (beta*feasibleBenchmarkMeanFixedSurplus B a D) s)) := by
  have hs1 : s < 1 := by linarith
  have h := ((feasibleBenchmarkGrowingWithin_refined B hB a D ha hs).add
    ((feasibleBenchmarkGrowingBetween_refined B hB a D ha hs1).const_mul alpha)).add
    ((feasibleBenchmarkGrowingBiasSquare_refined B hB a D ha hs1).const_mul beta)
  have he : feasibleRefinedRisk s + alpha*0 + beta*(-feasibleBenchmarkMeanFixedSurplus B a D*s) =
      feasibleRealSurplusRisk (beta*feasibleBenchmarkMeanFixedSurplus B a D) s := by
    unfold feasibleRealSurplusRisk
    ring
  rw [he] at h
  apply h.congr
  intro n
  unfold feasibleBenchmarkTwoWeightRisk
  ring

theorem feasibleBenchmarkGrowingEquilibrium_strictMin {ι : Type*} (B : Finset ι)
    (a : ι → ℕ) (D : ℕ) {beta t : ℝ} (hb : 0 ≤ beta) (ht : t < 1 / 2)
    (hne : t ≠ feasibleCanonicalSurplusDegree (beta * feasibleBenchmarkMeanFixedSurplus B a D)) :
    feasibleRealSurplusRisk (beta*feasibleBenchmarkMeanFixedSurplus B a D)
      (feasibleCanonicalSurplusDegree (beta*feasibleBenchmarkMeanFixedSurplus B a D)) <
    feasibleRealSurplusRisk (beta*feasibleBenchmarkMeanFixedSurplus B a D) t := by
  have hd : 0 ≤ beta*feasibleBenchmarkMeanFixedSurplus B a D := by
    apply mul_nonneg hb
    unfold feasibleBenchmarkMeanFixedSurplus
    apply feasibleBenchmarkMean_nonneg
    intro q _
    positivity
  obtain ⟨h0,h1,he⟩ := feasibleCanonicalSurplusDegree_spec hd
  exact feasibleRealSurplusDegree_strictMin hd h0 h1 ht he hne

end
end NRRGProportionalCutoff
