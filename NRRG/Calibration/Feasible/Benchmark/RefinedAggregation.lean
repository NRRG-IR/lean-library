import NRRG.Calibration.Feasible.Benchmark.WeightedVariance

/-! # Refined Aggregation -/

namespace NRRGProportionalCutoff
open Filter
open scoped Topology BigOperators
noncomputable section

theorem feasibleBenchmarkMean_tendsto {ι : Type*} (B : Finset ι)
    {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (h : ∀ q ∈ B, Tendsto (fun n : ℕ => f n q) atTop (𝓝 (g q))) :
    Tendsto (fun n : ℕ => feasibleBenchmarkMean B (f n)) atTop
      (𝓝 (feasibleBenchmarkMean B g)) := by
  classical
  unfold feasibleBenchmarkMean
  have hs : ∀ A : Finset ι,
      (∀ q ∈ A, Tendsto (fun n : ℕ => f n q) atTop (𝓝 (g q))) →
      Tendsto (fun n : ℕ => ∑ q ∈ A, f n q) atTop (𝓝 (∑ q ∈ A, g q)) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      simpa only [Finset.sum_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | @insert a A ha ih =>
      intro hA
      have h₁ := hA a (Finset.mem_insert_self a A)
      have h₂ := ih (fun q hq => hA q (Finset.mem_insert_of_mem hq))
      simpa only [Finset.sum_insert ha] using h₁.add h₂
  exact (hs B h).div_const (B.card : ℝ)

theorem feasibleBenchmarkShift_tendsto (a : ℕ) :
    Tendsto (fun n : ℕ => n+a) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k] with n hn
  omega

-- A generic transfer of a first-order limit to a shifted capacity.
theorem feasibleBenchmarkShift_scaled {f : ℕ → ℝ} {l : ℝ} (a : ℕ)
    (h : Tendsto (fun n : ℕ => (n : ℝ) * f n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n : ℝ) * f (n+a)) atTop (𝓝 l) := by
  have hh := (fixedSurplusInverseRatio_tendsto a).mul
    (h.comp (feasibleBenchmarkShift_tendsto a))
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hp : ((n+a : ℕ) : ℝ) ≠ 0 := by positivity
  change (n : ℝ) / ((n+a : ℕ) : ℝ) * (((n+a : ℕ) : ℝ) * f (n+a)) = _
  field_simp [hp]

-- Generic finite-mixture lemma: common limiting bias kills the first-order
-- change of the between-query central second moment.
theorem feasibleBenchmarkMoment_two_refined {ι : Type*} (B : Finset ι)
    (hB : B.Nonempty) {f g : ℕ → ι → ℝ} {c : ℝ} {l : ι → ℝ}
    (hf : ∀ q ∈ B, Tendsto (fun n : ℕ => f n q) atTop (𝓝 c))
    (hg : ∀ q ∈ B, Tendsto (fun n : ℕ => g n q) atTop (𝓝 c))
    (hd : ∀ q ∈ B, Tendsto (fun n : ℕ => (n : ℝ)*(f n q-g n q)) atTop (𝓝 (l q))) :
    Tendsto (fun n : ℕ => (n : ℝ)*(feasibleBenchmarkMoment B (f n) 2 -
      feasibleBenchmarkMoment B (g n) 2)) atTop (𝓝 0) := by
  have hmF := feasibleBenchmarkMean_tendsto B hf
  have hmG := feasibleBenchmarkMean_tendsto B hg
  rw [feasibleBenchmarkMean_const B hB] at hmF hmG
  have hmD := feasibleBenchmarkMean_tendsto B hd
  have hm : Tendsto (fun n : ℕ => (n : ℝ)*(feasibleBenchmarkMean B (f n) -
      feasibleBenchmarkMean B (g n))) atTop (𝓝 (feasibleBenchmarkMean B l)) := by
    apply hmD.congr
    intro n
    rw [feasibleBenchmarkMean_mul, feasibleBenchmarkMean_sub]
  have hsq : ∀ q ∈ B, Tendsto (fun n : ℕ => (n : ℝ)*(f n q ^ 2-g n q ^ 2))
      atTop (𝓝 (l q*(c+c))) := by
    intro q hq
    apply ((hd q hq).mul ((hf q hq).add (hg q hq))).congr
    intro n
    ring
  have hh := (feasibleBenchmarkMean_tendsto B hsq).sub (hm.mul (hmF.add hmG))
  have hz : feasibleBenchmarkMean B (fun q => l q*(c+c)) -
      feasibleBenchmarkMean B l*(c+c) = 0 := by
    have he : (fun q => l q*(c+c)) = (fun q => (c+c)*l q) := by
      funext q
      ring
    rw [he, feasibleBenchmarkMean_mul]
    ring
  rw [hz] at hh
  apply hh.congr
  intro n
  rw [feasibleBenchmarkMean_mul, feasibleBenchmarkMean_sub,
    feasibleBenchmarkMoment_two B hB, feasibleBenchmarkMoment_two B hB]
  ring

end
end NRRGProportionalCutoff
