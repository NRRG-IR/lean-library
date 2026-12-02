import NRRG.Calibration.Feasible.Benchmark.Consistency

/-! # Optimal Value -/

namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

def feasibleBenchmarkOptimalMSE {ι : Type*} (B : Finset ι)
    (a : ι → ℕ) (D n : ℕ) : ℝ :=
  sInf (Set.range (feasibleBenchmarkFullMSE B (feasibleBenchmarkGrowingCapacity a n) (n+D)))

theorem feasibleBenchmarkOptimalMSE_le {ι : Type*} (B : Finset ι)
    (a : ι → ℕ) (D n : ℕ) (t : ℝ) :
    feasibleBenchmarkOptimalMSE B a D n ≤
      feasibleBenchmarkFullMSE B (feasibleBenchmarkGrowingCapacity a n) (n+D) t := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨v,rfl⟩
    unfold feasibleBenchmarkFullMSE
    apply feasibleBenchmarkMean_nonneg
    intro q _
    exact feasibleFullMSE_nonneg_global _ _ _
  · exact ⟨t,rfl⟩

theorem feasibleBenchmarkGrowingOptimalValue_tendsto {ι : Type*}
    (B : Finset ι) (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ)
    (ha : ∀ q ∈ B, a q ≤ D) :
    Tendsto (fun n : ℕ => 6*(n : ℝ)*(feasibleBenchmarkOptimalMSE B a D n -
      feasibleBenchmarkFullMSE B (feasibleBenchmarkGrowingCapacity a n) (n+D) 0))
      atTop (𝓝 (feasibleRealSurplusRisk (feasibleBenchmarkMeanFixedSurplus B a D)
        (feasibleCanonicalSurplusDegree (feasibleBenchmarkMeanFixedSurplus B a D)))) := by
  let d := feasibleBenchmarkMeanFixedSurplus B a D
  let u := feasibleCanonicalSurplusDegree d
  have hd : 0 ≤ d := by
    unfold d feasibleBenchmarkMeanFixedSurplus
    apply feasibleBenchmarkMean_nonneg
    intro q _
    positivity
  obtain ⟨hu,hu',_⟩ := feasibleCanonicalSurplusDegree_spec hd
  have hmin : ∀ t : ℝ, t < 1/2 → feasibleRealSurplusRisk d u ≤ feasibleRealSurplusRisk d t := by
    intro t ht
    have hq := feasibleCanonicalSurplusDegree_quadratic hd ht
    have hn : 0 ≤ (1+d/8)*(feasibleRefinedCoordinate t-feasibleRefinedCoordinate u)^2 := by
        positivity
    change (1+d/8)*(feasibleRefinedCoordinate t-feasibleRefinedCoordinate u)^2 ≤
        feasibleRealSurplusRisk d t-feasibleRealSurplusRisk d u at hq
    linarith
  have hz := hmin 0 (by norm_num)
  rw [show feasibleRealSurplusRisk d 0 = 0 by norm_num [feasibleRealSurplusRisk,
      feasibleRefinedRisk]] at hz
  obtain ⟨l,r,hl,hr,hr',hc⟩ := feasibleBenchmarkGrowingMSE_containment B hB a D ha 1
  let R := max u r
  have hR : R < 1/2 := max_lt hu' hr'
  have hlR : l ≤ R := le_trans (by linarith : l ≤ r) (le_max_right _ _)
  apply Metric.tendsto_nhds.2
  intro e he
  obtain ⟨N,hN⟩ := feasibleBenchmarkGrowingMSE_uniform B hB a D ha hlR hR (e/2) (by positivity)
  filter_upwards [hc, eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with n hn hcap hpos
  have hp : 0 < 6*(n : ℝ) := by
    have : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  let m := feasibleBenchmarkFullMSE B (feasibleBenchmarkGrowingCapacity a n) (n+D)
  have hall : ∀ t : ℝ, feasibleRealSurplusRisk d u-e/2 ≤ 6*(n : ℝ)*(m t-m 0) := by
    intro t
    change _ ≤ feasibleBenchmarkScaledMSE B a D n t
    by_cases ht : feasibleBenchmarkScaledMSE B a D n t ≤ 1
    · obtain ⟨htl,htr⟩ := hn t ht
      have hv := hN n hcap t htl.le (htr.le.trans (le_max_right _ _))
      change |feasibleBenchmarkScaledMSE B a D n t-feasibleRealSurplusRisk d t| < e/2 at hv
      linarith [hmin t (htr.trans hr'), (abs_lt.mp hv).1]
    · linarith
  have hlo : m 0+(feasibleRealSurplusRisk d u-e/2)/(6*(n : ℝ)) ≤
      feasibleBenchmarkOptimalMSE B a D n := by
    apply le_csInf (Set.range_nonempty _)
    rintro x ⟨t,rfl⟩
    change _ ≤ m t
    have ht := (div_le_iff₀ hp).2 (by
      simpa only [mul_comm (6*(n : ℝ)) (m t-m 0)] using hall t :
        feasibleRealSurplusRisk d u-e/2 ≤ (m t-m 0)*(6*(n : ℝ)))
    linarith
  have hlo' := (div_le_iff₀ hp).1 (show (feasibleRealSurplusRisk d u-e/2)/(6*(n : ℝ)) ≤
      feasibleBenchmarkOptimalMSE B a D n-m 0 by linarith)
  have hhi := mul_le_mul_of_nonneg_left (sub_le_sub_right
      (feasibleBenchmarkOptimalMSE_le B a D n u) (m 0)) hp.le
  have hv := hN n hcap u (by linarith) (le_max_left _ _)
  change |6*(n : ℝ)*(m u-m 0)-feasibleRealSurplusRisk d u| < e/2 at hv
  change dist (6*(n : ℝ)*(feasibleBenchmarkOptimalMSE B a D n-m 0)) (feasibleRealSurplusRisk d u) <
      e
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith [(abs_lt.mp hv).2]⟩

theorem feasibleBenchmarkGrowingMSE_consistency_iff {ι : Type*}
    (B : Finset ι) (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ)
    (ha : ∀ q ∈ B, a q ≤ D) (s : ℕ → ℝ) :
    Tendsto s atTop (𝓝 (feasibleCanonicalSurplusDegree (feasibleBenchmarkMeanFixedSurplus B a D))) ↔
    Tendsto (fun n : ℕ => (n : ℝ)*(feasibleBenchmarkFullMSE B
      (feasibleBenchmarkGrowingCapacity a n) (n+D) (s n)-feasibleBenchmarkOptimalMSE B a D n)) atTop
          (𝓝 0) := by
  let d := feasibleBenchmarkMeanFixedSurplus B a D
  let u := feasibleCanonicalSurplusDegree d
  have hd : 0 ≤ d := by
    unfold d feasibleBenchmarkMeanFixedSurplus
    apply feasibleBenchmarkMean_nonneg
    intro q _
    positivity
  obtain ⟨hu,hu',_⟩ := feasibleCanonicalSurplusDegree_spec hd
  constructor
  · intro hs
    have hcont : ContinuousAt (feasibleRealSurplusRisk d) u := by
      unfold feasibleRealSurplusRisk feasibleRefinedRisk
      have h₁ : 1-2*u ≠ 0 := by linarith
      have h₂ : 1-u ≠ 0 := by linarith
      fun_prop
    have hf := hcont.tendsto.comp hs
    let r : ℝ := (1/2-u)/2
    have hr : 0 < r := by dsimp [r]; linarith
    have hb : u+r < 1/2 := by dsimp [r]; linarith
    have hm : Tendsto (fun n : ℕ => feasibleBenchmarkScaledMSE B a D n (s n)) atTop (𝓝
        (feasibleRealSurplusRisk d u)) := by
      apply Metric.tendsto_nhds.2
      intro e he
      obtain ⟨N,hN⟩ := feasibleBenchmarkGrowingMSE_uniform B hB a D ha
          (show u-r ≤ u+r by linarith) hb (e/2) (by positivity)
      filter_upwards [Metric.tendsto_nhds.1 hs r hr, Metric.tendsto_nhds.1 hf (e/2)
          (by positivity), eventually_ge_atTop N] with n hn hfn hcap
      change dist (s n) u < r at hn
      rw [Real.dist_eq] at hn hfn ⊢
      obtain ⟨hl,hh⟩ := abs_lt.mp hn
      have hv := hN n hcap (s n) (by linarith) (by linarith)
      change |feasibleBenchmarkScaledMSE B a D n (s n)-feasibleRealSurplusRisk d (s n)| < e/2 at hv
      change |feasibleRealSurplusRisk d (s n)-feasibleRealSurplusRisk d u| < e/2 at hfn
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hv).1,(abs_lt.mp hfn).1], by
          linarith [(abs_lt.mp hv).2,(abs_lt.mp hfn).2]⟩
    have h := hm.sub (feasibleBenchmarkGrowingOptimalValue_tendsto B hB a D ha)
    change Tendsto _ atTop (𝓝 (feasibleRealSurplusRisk d u-feasibleRealSurplusRisk d u)) at h
    rw [sub_self] at h
    have hh := h.const_mul (1/6 : ℝ)
    rw [mul_zero] at hh
    apply hh.congr
    intro n
    unfold feasibleBenchmarkScaledMSE
    ring
  · intro hs
    apply feasibleBenchmarkGrowingMSE_approximate_consistency B hB a D ha s
    intro e he
    filter_upwards [Metric.tendsto_nhds.1 hs (e/6) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    intro t
    have hi := feasibleBenchmarkOptimalMSE_le B a D n t
    have hp := mul_le_mul_of_nonneg_left hi (show 0 ≤ (n : ℝ) by positivity)
    have hupper := (abs_lt.mp hn).2
    unfold feasibleBenchmarkScaledMSE
    linarith

end
end NRRGProportionalCutoff
