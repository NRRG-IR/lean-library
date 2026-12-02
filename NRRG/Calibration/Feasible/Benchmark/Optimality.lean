import NRRG.Calibration.Feasible.Benchmark.Aggregation

/-! Collection I — Phase III.9: aggregated limiting surplus risk and heterogeneity cost. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

def feasibleBenchmarkRisk {ι : Type*} (B : Finset ι) (C : ι → ℕ) (s : ℝ) : ℝ :=
  feasibleBenchmarkMean B (fun q => feasibleRealSurplusRisk (feasibleBenchmarkSurplus B C q) s)

def feasibleBenchmarkDegree {ι : Type*} (B : Finset ι) (C : ι → ℕ) : ℝ :=
  feasibleCanonicalSurplusDegree (feasibleBenchmarkMean B (feasibleBenchmarkSurplus B C))

def feasibleBenchmarkJensenGap {ι : Type*} (B : Finset ι) (C : ι → ℕ) : ℝ :=
  feasibleBenchmarkMean B (fun q => feasibleCanonicalSurplusGain (feasibleBenchmarkSurplus B C q)) -
    feasibleCanonicalSurplusGain (feasibleBenchmarkMean B (feasibleBenchmarkSurplus B C))

theorem feasibleBenchmarkMean_mono {ι : Type*} (B : Finset ι) {f g : ι → ℝ}
    (h : ∀ q ∈ B, f q ≤ g q) : feasibleBenchmarkMean B f ≤ feasibleBenchmarkMean B g := by
  unfold feasibleBenchmarkMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

theorem feasibleBenchmarkMean_nonneg {ι : Type*} (B : Finset ι) {f : ι → ℝ}
    (h : ∀ q ∈ B, 0 ≤ f q) : 0 ≤ feasibleBenchmarkMean B f := by
  unfold feasibleBenchmarkMean
  exact div_nonneg (Finset.sum_nonneg h) (by positivity)

theorem feasibleBenchmarkMean_sub {ι : Type*} (B : Finset ι) (f g : ι → ℝ) :
    feasibleBenchmarkMean B (fun q => f q - g q) =
      feasibleBenchmarkMean B f - feasibleBenchmarkMean B g := by
  unfold feasibleBenchmarkMean
  rw [Finset.sum_sub_distrib, sub_div]

theorem feasibleBenchmarkMean_mul {ι : Type*} (B : Finset ι) (a : ℝ) (f : ι → ℝ) :
    feasibleBenchmarkMean B (fun q => a * f q) = a * feasibleBenchmarkMean B f := by
  unfold feasibleBenchmarkMean
  rw [← Finset.mul_sum, mul_div_assoc]

theorem feasibleBenchmarkMean_const {ι : Type*} (B : Finset ι) (hB : B.Nonempty) (a : ℝ) :
    feasibleBenchmarkMean B (fun _ => a) = a := by
  have hn : (B.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hB).ne'
  unfold feasibleBenchmarkMean
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem feasibleBenchmarkSurplus_mean_nonneg {ι : Type*} (B : Finset ι) (C : ι → ℕ) :
    0 ≤ feasibleBenchmarkMean B (feasibleBenchmarkSurplus B C) := by
  apply feasibleBenchmarkMean_nonneg
  intro q _
  unfold feasibleBenchmarkSurplus
  positivity

theorem feasibleBenchmarkRisk_reduce {ι : Type*} (B : Finset ι) (hB : B.Nonempty)
    (C : ι → ℕ) (s : ℝ) :
    feasibleBenchmarkRisk B C s =
      feasibleRealSurplusRisk (feasibleBenchmarkMean B (feasibleBenchmarkSurplus B C)) s := by
  unfold feasibleBenchmarkRisk feasibleRealSurplusRisk
  rw [feasibleBenchmarkMean_reflection B hB]
  have h : feasibleBenchmarkMean B (fun q => feasibleBenchmarkSurplus B C q * s) =
      s * feasibleBenchmarkMean B (feasibleBenchmarkSurplus B C) := by
    calc
      _ = feasibleBenchmarkMean B (fun q => s * feasibleBenchmarkSurplus B C q) := by
        congr 1
        funext q
        exact mul_comm _ _
      _ = _ := feasibleBenchmarkMean_mul B s _
  rw [h, mul_comm s]

theorem feasibleBenchmarkDegree_capacity {ι : Type*} (B : Finset ι) (hB : B.Nonempty) (C : ι → ℕ) :
    feasibleBenchmarkDegree B C = feasibleCanonicalSurplusDegree
      ((feasibleBenchmarkCapacity B C : ℝ) + 1 - feasibleBenchmarkMean B (fun q => (C q : ℝ))) := by
  unfold feasibleBenchmarkDegree
  rw [feasibleBenchmarkSurplus_mean B hB C]
  simp only [feasibleBenchmarkCutoff, Nat.cast_add, Nat.cast_one]

theorem feasibleBenchmarkDegree_strictMin {ι : Type*} (B : Finset ι) (hB : B.Nonempty)
    (C : ι → ℕ) {s : ℝ} (hs : s < 1 / 2) (hne : s ≠ feasibleBenchmarkDegree B C) :
    feasibleBenchmarkRisk B C (feasibleBenchmarkDegree B C) < feasibleBenchmarkRisk B C s := by
  have hd := feasibleBenchmarkSurplus_mean_nonneg B C
  obtain ⟨h0, h1, hb⟩ := feasibleCanonicalSurplusDegree_spec hd
  rw [feasibleBenchmarkRisk_reduce B hB, feasibleBenchmarkRisk_reduce B hB]
  exact feasibleRealSurplusDegree_strictMin hd h0 h1 hs hb hne

theorem feasibleBenchmarkRisk_optimalValue {ι : Type*} (B : Finset ι) (hB : B.Nonempty)
    (C : ι → ℕ) :
    feasibleBenchmarkRisk B C (feasibleBenchmarkDegree B C) =
      -feasibleCanonicalSurplusGain (feasibleBenchmarkMean B (feasibleBenchmarkSurplus B C)) := by
  rw [feasibleBenchmarkRisk_reduce B hB]
  unfold feasibleBenchmarkDegree feasibleCanonicalSurplusGain feasibleSurplusImprovement
  ring

theorem feasibleBenchmarkJensenGap_bregman {ι : Type*} (B : Finset ι) (hB : B.Nonempty)
    (C : ι → ℕ) :
    feasibleBenchmarkJensenGap B C = feasibleBenchmarkMean B (fun q =>
      feasibleCanonicalSurplusGap (feasibleBenchmarkSurplus B C q)
        (feasibleBenchmarkMean B (feasibleBenchmarkSurplus B C))) := by
  let m := feasibleBenchmarkMean B (feasibleBenchmarkSurplus B C)
  change feasibleBenchmarkMean B (fun q => feasibleCanonicalSurplusGain
      (feasibleBenchmarkSurplus B C q)) -
    feasibleCanonicalSurplusGain m = feasibleBenchmarkMean B (fun q => feasibleCanonicalSurplusGap
        (feasibleBenchmarkSurplus B C q) m)
  unfold feasibleCanonicalSurplusGap
  rw [feasibleBenchmarkMean_sub, feasibleBenchmarkMean_sub, feasibleBenchmarkMean_const B hB,
    feasibleBenchmarkMean_mul, feasibleBenchmarkMean_sub, feasibleBenchmarkMean_const B hB]
  change feasibleBenchmarkMean B (fun q => feasibleCanonicalSurplusGain
      (feasibleBenchmarkSurplus B C q)) -
    feasibleCanonicalSurplusGain m =
    feasibleBenchmarkMean B (fun q => feasibleCanonicalSurplusGain
        (feasibleBenchmarkSurplus B C q)) -
    feasibleCanonicalSurplusGain m - feasibleCanonicalSurplusDegree m * (m - m)
  ring

theorem feasibleBenchmarkJensenGap_nonneg {ι : Type*} (B : Finset ι) (hB : B.Nonempty) (C : ι → ℕ) :
    0 ≤ feasibleBenchmarkJensenGap B C := by
  rw [feasibleBenchmarkJensenGap_bregman B hB C]
  apply feasibleBenchmarkMean_nonneg
  intro q _
  exact feasibleCanonicalSurplusGap_nonneg (feasibleBenchmarkSurplus_mean_nonneg B C)
    (by unfold feasibleBenchmarkSurplus; positivity)

theorem feasibleBenchmarkJensenGap_variance_bound {ι : Type*} (B : Finset ι) (hB : B.Nonempty)
    (C : ι → ℕ) :
    feasibleBenchmarkJensenGap B C ≤ (1/2 : ℝ) * feasibleBenchmarkMoment B (fun q => (C q : ℝ)) 2 :=
        by
  rw [← feasibleBenchmarkSurplus_variance B hB C, feasibleBenchmarkJensenGap_bregman B hB C]
  unfold feasibleBenchmarkMoment
  rw [← feasibleBenchmarkMean_mul]
  apply feasibleBenchmarkMean_mono
  intro q _
  exact feasibleCanonicalSurplusGap_upper (feasibleBenchmarkSurplus_mean_nonneg B C)
    (by unfold feasibleBenchmarkSurplus; positivity)

end
end NRRGProportionalCutoff
