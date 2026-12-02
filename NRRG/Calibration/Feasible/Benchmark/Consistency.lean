import NRRG.Calibration.Feasible.Benchmark.UniformRisk

/-! # Consistency -/

namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

/-- Canonical quadratic separation for real nonnegative surplus. -/
theorem feasibleCanonicalSurplusDegree_quadratic {d t : ℝ}
    (hd : 0 ≤ d) (ht : t < 1 / 2) :
    (1+d/8)*(feasibleRefinedCoordinate t-
      feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree d))^2 ≤
      feasibleRealSurplusRisk d t -
      feasibleRealSurplusRisk d (feasibleCanonicalSurplusDegree d) := by
  obtain ⟨hu,hu',he⟩ := feasibleCanonicalSurplusDegree_spec hd
  obtain ⟨hv0,hv1⟩ := feasibleRefinedCoordinate_mem ht
  rw [feasibleRealSurplusRisk_coordinate d ht, feasibleRealSurplusRisk_coordinate d hu']
  exact feasibleSurplusRatioRisk_quadratic_strong hd
    (show 0 < feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree d) from
      div_pos hu (by linarith)) (feasibleRefinedCoordinate_mem hu').2 hv0 hv1 he

/-- Comparison with the canonical degree and zero suffices for global consistency. -/
theorem feasibleBenchmarkGrowingMSE_compare_consistency {ι : Type*}
    (B : Finset ι) (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ)
    (ha : ∀ q ∈ B, a q ≤ D) (s : ℕ → ℝ)
    (hbound : ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, feasibleBenchmarkScaledMSE B a D n (s n) ≤ M)
    (hcmp : ∀ e > 0, ∀ᶠ n : ℕ in atTop,
      feasibleBenchmarkScaledMSE B a D n (s n) ≤
      feasibleBenchmarkScaledMSE B a D n
        (feasibleCanonicalSurplusDegree (feasibleBenchmarkMeanFixedSurplus B a D)) + e) :
    Tendsto s atTop (𝓝 (feasibleCanonicalSurplusDegree
        (feasibleBenchmarkMeanFixedSurplus B a D))) := by
  let d := feasibleBenchmarkMeanFixedSurplus B a D
  let u := feasibleCanonicalSurplusDegree d
  have hd : 0 ≤ d := by
    unfold d feasibleBenchmarkMeanFixedSurplus
    apply feasibleBenchmarkMean_nonneg
    intro q _
    positivity
  obtain ⟨hu,hu',_⟩ := feasibleCanonicalSurplusDegree_spec hd
  change 0 < u at hu
  change u < 1/2 at hu'
  obtain ⟨M,hM⟩ := hbound
  obtain ⟨l,r,hl,hr,hr',hc⟩ := feasibleBenchmarkGrowingMSE_containment B hB a D ha M
  have hcontain : ∀ᶠ n : ℕ in atTop, l < s n ∧ s n < r := by
    filter_upwards [hc,hM] with n hn hm
    exact hn (s n) hm
  let R : ℝ := max u r
  have hR : R < 1/2 := max_lt hu' hr'
  have hlR : l ≤ R := le_trans (by linarith : l ≤ r) (le_max_right _ _)
  change Tendsto s atTop (𝓝 u)
  apply Metric.tendsto_nhds.2
  intro e he
  let z : ℝ := e/(1-l)
  have hz : 0 < z := div_pos he (by linarith)
  let δ : ℝ := z^2/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := feasibleBenchmarkGrowingMSE_uniform B hB a D ha hlR hR δ hδ
  filter_upwards [hcontain, hcmp δ hδ, eventually_ge_atTop N] with n hn hcomp hcap
  have hsn : s n < 1/2 := hn.2.trans hr'
  have h1 := abs_lt.mp (hN n hcap (s n) hn.1.le (hn.2.le.trans (le_max_right _ _)))
  have h2 := abs_lt.mp (hN n hcap u (by linarith) (le_max_left _ _))
  change feasibleBenchmarkScaledMSE B a D n (s n) ≤ feasibleBenchmarkScaledMSE B a D n u +
      δ at hcomp
  let x := feasibleRefinedCoordinate (s n)-feasibleRefinedCoordinate u
  have hgap := feasibleCanonicalSurplusDegree_quadratic hd hsn
  change (1+d/8)*x^2 ≤ feasibleRealSurplusRisk d (s n)-feasibleRealSurplusRisk d u at hgap
  have hw : x^2 ≤ (1+d/8)*x^2 := by
    calc
      x^2 = 1*x^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
  have hweak := hw.trans hgap
  have hlow := h1.1
  have hhigh := h2.2
  change -δ < feasibleBenchmarkScaledMSE B a D n (s n)-feasibleRealSurplusRisk d (s n) at hlow
  change feasibleBenchmarkScaledMSE B a D n u-feasibleRealSurplusRisk d u < δ at hhigh
  have hsq : x^2 < z^2 := by
    dsimp [δ] at hlow hhigh hcomp
    have hzsq : 0 < z^2 := by positivity
    linarith [hweak, hlow, hhigh, hcomp, hzsq]
  have hx : |x| < z := by
    by_contra hnz
    have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hnz)) (show 0 ≤ |x|+z by positivity)
    rw [show (|x|-z)*(|x|+z) = |x|^2-z^2 by ring, sq_abs] at hp
    linarith
  have hp : 0 < 1-s n := by linarith
  have hpu : 0 < 1-u := by linarith
  have hid : s n-u = x*((1-s n)*(1-u)) := by
    dsimp [x, feasibleRefinedCoordinate]
    field_simp [hp.ne', hpu.ne']
    ring
  have hb : (1-s n)*(1-u) ≤ 1-l := by
    calc
      _ ≤ (1-s n)*1 := mul_le_mul_of_nonneg_left (by linarith) hp.le
      _ ≤ 1-l := by linarith [hn.1]
  rw [Real.dist_eq, hid, abs_mul, abs_of_pos (mul_pos hp hpu)]
  calc
    _ ≤ |x| * (1-l) := mul_le_mul_of_nonneg_left hb (abs_nonneg x)
    _ < z*(1-l) := mul_lt_mul_of_pos_right hx (by linarith)
    _ = e := by dsimp [z]; field_simp [show 1-l ≠ 0 by linarith]

/-- Global approximate minimizers converge to the canonical mean-surplus degree. -/
theorem feasibleBenchmarkGrowingMSE_approximate_consistency {ι : Type*}
    (B : Finset ι) (hB : B.Nonempty) (a : ι → ℕ) (D : ℕ)
    (ha : ∀ q ∈ B, a q ≤ D) (s : ℕ → ℝ)
    (h : ∀ e > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      feasibleBenchmarkScaledMSE B a D n (s n) ≤ feasibleBenchmarkScaledMSE B a D n t + e) :
    Tendsto s atTop (𝓝 (feasibleCanonicalSurplusDegree
        (feasibleBenchmarkMeanFixedSurplus B a D))) := by
  apply feasibleBenchmarkGrowingMSE_compare_consistency B hB a D ha s
  · refine ⟨1, ?_⟩
    filter_upwards [h 1 (by norm_num)] with n hn
    have hz := hn 0
    simpa [feasibleBenchmarkScaledMSE] using hz
  · intro e he
    filter_upwards [h e he] with n hn
    exact hn _

end
end NRRGProportionalCutoff
