import NRRG.Calibration.Feasible.Benchmark.HeterogeneityCost

/-! Bregman representation and exact vanishing of growing benchmark heterogeneity. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology BigOperators
noncomputable section

theorem feasibleBenchmarkGrowingJensenGap_bregman {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ) :
    feasibleBenchmarkGrowingJensenGap B a D = feasibleBenchmarkMean B (fun q =>
      feasibleCanonicalSurplusGap ((D-a q : ℕ) : ℝ)
        (feasibleBenchmarkMeanFixedSurplus B a D)) := by
  let f : ι → ℝ := fun q => ((D-a q : ℕ) : ℝ)
  let m := feasibleBenchmarkMean B f
  change feasibleBenchmarkMean B (fun q => feasibleCanonicalSurplusGain (f q)) -
    feasibleCanonicalSurplusGain m = feasibleBenchmarkMean B
        (fun q => feasibleCanonicalSurplusGap (f q) m)
  unfold feasibleCanonicalSurplusGap
  rw [feasibleBenchmarkMean_sub, feasibleBenchmarkMean_sub, feasibleBenchmarkMean_const B hB,
    feasibleBenchmarkMean_mul, feasibleBenchmarkMean_sub, feasibleBenchmarkMean_const B hB]
  change _ = feasibleBenchmarkMean B (fun q => feasibleCanonicalSurplusGain (f q)) -
    feasibleCanonicalSurplusGain m - feasibleCanonicalSurplusDegree m * (m-m)
  ring

theorem feasibleBenchmarkGrowingJensenGap_bounds {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ) :
    feasibleBenchmarkMean B (fun q =>
      (feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree
          (feasibleBenchmarkMeanFixedSurplus B a D)) -
       feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree ((D-a q : ℕ) : ℝ)))^2) ≤
      feasibleBenchmarkGrowingJensenGap B a D ∧
    feasibleBenchmarkGrowingJensenGap B a D ≤ (1/2 : ℝ) *
      feasibleBenchmarkMoment B (fun q => ((D-a q : ℕ) : ℝ)) 2 := by
  have hm : 0 ≤ feasibleBenchmarkMeanFixedSurplus B a D := by
    unfold feasibleBenchmarkMeanFixedSurplus
    apply feasibleBenchmarkMean_nonneg
    intro q _
    positivity
  rw [feasibleBenchmarkGrowingJensenGap_bregman B hB a D]
  constructor
  · apply feasibleBenchmarkMean_mono
    intro q _
    exact feasibleCanonicalSurplusGap_quadratic_unit hm (by positivity)
  · unfold feasibleBenchmarkMoment
    rw [← feasibleBenchmarkMean_mul]
    apply feasibleBenchmarkMean_mono
    intro q _
    exact feasibleCanonicalSurplusGap_upper hm (by positivity)

theorem feasibleBenchmarkGrowingJensenGap_eq_zero_iff {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ) :
    feasibleBenchmarkGrowingJensenGap B a D = 0 ↔
      ∀ q ∈ B, ((D-a q : ℕ) : ℝ) = feasibleBenchmarkMeanFixedSurplus B a D := by
  let m := feasibleBenchmarkMeanFixedSurplus B a D
  let f : ι → ℝ := fun q => ((D-a q : ℕ) : ℝ)
  have hm : 0 ≤ m := by
    unfold m feasibleBenchmarkMeanFixedSurplus
    apply feasibleBenchmarkMean_nonneg
    intro q _
    positivity
  have hb := feasibleBenchmarkGrowingJensenGap_bounds B hB a D
  constructor
  · intro hz q hq
    let g : ι → ℝ := fun t => (feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree m) -
      feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree (f t)))^2
    have hg : feasibleBenchmarkMean B g ≤ 0 := by
      rw [hz] at hb
      exact hb.1
    have hsingle := feasibleBenchmarkMean_selected_upper B hq g 0 0
      (fun t _ => by dsimp [g]; positivity) hg
    have hzero : g q ≤ 0 := by simpa using hsingle
    have hc : feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree m) =
        feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree (f q)) := by
      dsimp [g] at hzero
      have he : (feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree m) -
        feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree (f q))) = 0 := by
        by_contra hn
        have hp := sq_pos_of_ne_zero hn
        linarith
      exact sub_eq_zero.mp he
    have hf : 0 ≤ f q := by dsimp [f]; positivity
    have hs := congrArg feasibleRefinedInverse hc
    rw [feasibleRefinedInverse_coordinate (feasibleCanonicalSurplusDegree_spec hm).2.1,
      feasibleRefinedInverse_coordinate (feasibleCanonicalSurplusDegree_spec hf).2.1] at hs
    change f q = m
    rcases lt_trichotomy (f q) m with h | h | h
    · exact False.elim ((ne_of_lt (feasibleCanonicalSurplusDegree_strictMono hf h)) hs.symm)
    · exact h
    · exact False.elim ((ne_of_lt (feasibleCanonicalSurplusDegree_strictMono hm h)) hs)
  · intro h
    rw [feasibleBenchmarkGrowingJensenGap_bregman B hB a D]
    apply le_antisymm
    · calc
        _ ≤ feasibleBenchmarkMean B (fun _ => (0 : ℝ)) := by
          apply feasibleBenchmarkMean_mono
          intro q hq
          rw [h q hq]
          unfold feasibleCanonicalSurplusGap
          simp
        _ = 0 := feasibleBenchmarkMean_const B hB 0
    · apply feasibleBenchmarkMean_nonneg
      intro q _
      exact feasibleCanonicalSurplusGap_nonneg hm (by positivity)

theorem feasibleBenchmarkGrowingJensenGap_eq_zero_iff_offsets {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D) :
    feasibleBenchmarkGrowingJensenGap B a D = 0 ↔ ∀ q ∈ B, ∀ t ∈ B, a q = a t := by
  rw [feasibleBenchmarkGrowingJensenGap_eq_zero_iff B hB a D]
  constructor
  · intro h q hq t ht
    have he : ((D-a q : ℕ) : ℝ) = ((D-a t : ℕ) : ℝ) := (h q hq).trans (h t ht).symm
    have hn : D-a q = D-a t := by exact_mod_cast he
    have hqa := ha q hq
    have hta := ha t ht
    omega
  · intro h q hq
    unfold feasibleBenchmarkMeanFixedSurplus
    symm
    calc
      _ = feasibleBenchmarkMean B (fun _ => ((D-a q : ℕ) : ℝ)) := by
        apply le_antisymm <;> apply feasibleBenchmarkMean_mono <;> intro t ht <;> rw [h t ht q hq]
      _ = _ := feasibleBenchmarkMean_const B hB _

theorem feasibleBenchmarkHeterogeneityCost_zero_limit_iff {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ) (ha : ∀ q ∈ B, a q ≤ D) :
    Tendsto (fun n : ℕ => 6*(n : ℝ)*feasibleBenchmarkHeterogeneityCost B a D n) atTop (𝓝 0) ↔
      ∀ q ∈ B, ∀ t ∈ B, a q = a t := by
  have h := feasibleBenchmarkHeterogeneityCost_tendsto B hB a D ha
  rw [← feasibleBenchmarkGrowingJensenGap_eq_zero_iff_offsets B hB a D ha]
  constructor
  · intro hz
    exact tendsto_nhds_unique h hz
  · intro hz
    simpa only [hz] using h

end
end NRRGProportionalCutoff
