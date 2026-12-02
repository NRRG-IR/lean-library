import NRRG.Calibration.Feasible.Surplus.DualityGap
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Collection I — Phase III.6D.2: convex duality and marginal surplus value. -/
namespace NRRGProportionalCutoff
noncomputable section
open Filter Set
open scoped Topology

theorem feasibleCanonicalSurplusGain_conjugate {d : ℝ} (hd : 0 ≤ d) :
    IsGreatest ((fun s : ℝ => d*s - feasibleRefinedRisk s) '' Iio (1/2 : ℝ))
      (feasibleCanonicalSurplusGain d) := by
  obtain ⟨hs0, hs, hb⟩ := feasibleCanonicalSurplusDegree_spec hd
  constructor
  · refine ⟨feasibleCanonicalSurplusDegree d, hs, ?_⟩
    unfold feasibleCanonicalSurplusGain feasibleSurplusImprovement feasibleRealSurplusRisk
    ring
  · rintro y ⟨t, ht, rfl⟩
    change t < 1/2 at ht
    have hm : feasibleRealSurplusRisk d (feasibleCanonicalSurplusDegree d) ≤
        feasibleRealSurplusRisk d t := by
      by_cases h : t = feasibleCanonicalSurplusDegree d
      · rw [h]
      · exact (feasibleRealSurplusDegree_strictMin hd hs0 hs ht hb h).le
    unfold feasibleCanonicalSurplusGain feasibleSurplusImprovement
    unfold feasibleRealSurplusRisk at hm ⊢
    linarith

theorem feasibleCanonicalSurplusGap_nonneg {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ feasibleCanonicalSurplusGap e d :=
  le_trans (sq_nonneg _) (feasibleCanonicalSurplusGap_quadratic_unit hd he)

theorem feasibleCanonicalSurplusGap_upper {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    feasibleCanonicalSurplusGap e d ≤ (1/2 : ℝ)*(e-d)^2 := by
  have h := feasibleCanonicalSurplusGap_symm d e
  have hr := feasibleCanonicalSurplusGap_nonneg he hd
  have hl := feasibleCanonicalSurplusDegree_lipschitz hd he
  calc
    feasibleCanonicalSurplusGap e d ≤ (e-d)*(feasibleCanonicalSurplusDegree e -
        feasibleCanonicalSurplusDegree d) := by linarith
    _ ≤ |(e-d)*(feasibleCanonicalSurplusDegree e-feasibleCanonicalSurplusDegree d)| := le_abs_self _
    _ ≤ (1/2 : ℝ)*(e-d)^2 := by
      rw [abs_mul]
      calc
        |e-d| * |feasibleCanonicalSurplusDegree e-feasibleCanonicalSurplusDegree d| ≤
            |e-d| * ((1/2 : ℝ)*|e-d|) := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
        _ = (1/2 : ℝ)*(e-d)^2 := by rw [← sq_abs (e-d)]; ring

theorem feasibleCanonicalSurplusGain_hasDerivWithinAt {d : ℝ} (hd : 0 ≤ d) :
    HasDerivWithinAt feasibleCanonicalSurplusGain (feasibleCanonicalSurplusDegree d)
      (Ici 0) d := by
  rw [hasDerivWithinAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hn0 : ∀ᶠ e : ℝ in 𝓝 d, ‖e-d‖ < 2*c := by
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨2*c, by positivity, ?_⟩
    intro e he
    simpa [Real.dist_eq] using he
  have hn : ∀ᶠ e : ℝ in 𝓝[Ici 0] d, ‖e-d‖ < 2*c :=
    hn0.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hn] with e he hn
  have he0 : 0 ≤ e := he
  have h0 := feasibleCanonicalSurplusGap_nonneg hd he0
  have h1 := feasibleCanonicalSurplusGap_upper hd he0
  have h2 : (1/2 : ℝ)*(e-d)^2 ≤ c*|e-d| := by
    rw [← sq_abs (e-d)]
    rw [Real.norm_eq_abs] at hn
    nlinarith only [mul_nonneg (abs_nonneg (e-d)) (show 0 ≤ 2*c-|e-d| by linarith)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hgap : feasibleCanonicalSurplusGain e-feasibleCanonicalSurplusGain d-
      (e-d)*feasibleCanonicalSurplusDegree d = feasibleCanonicalSurplusGap e d := by
    unfold feasibleCanonicalSurplusGap
    ring
  change |feasibleCanonicalSurplusGain e-feasibleCanonicalSurplusGain d-
    (e-d)*feasibleCanonicalSurplusDegree d| ≤ c*|e-d|
  rw [hgap, abs_of_nonneg h0]
  exact h1.trans h2

theorem feasibleCanonicalSurplusGain_hasDerivAt {d : ℝ} (hd : 0 < d) :
    HasDerivAt feasibleCanonicalSurplusGain (feasibleCanonicalSurplusDegree d) d :=
  (feasibleCanonicalSurplusGain_hasDerivWithinAt hd.le).hasDerivAt
    (Ici_mem_nhds hd)

theorem feasibleCanonicalSurplusGain_deriv {d : ℝ} (hd : 0 < d) :
    deriv feasibleCanonicalSurplusGain d = feasibleCanonicalSurplusDegree d :=
  (feasibleCanonicalSurplusGain_hasDerivAt hd).deriv

theorem feasibleCanonicalSurplusGain_bregman {d e : ℝ} (hd : 0 < d) :
    feasibleCanonicalSurplusGain e-feasibleCanonicalSurplusGain d-
      deriv feasibleCanonicalSurplusGain d*(e-d) =
      feasibleRealSurplusRisk e (feasibleCanonicalSurplusDegree d)-
      feasibleRealSurplusRisk e (feasibleCanonicalSurplusDegree e) := by
  rw [feasibleCanonicalSurplusGain_deriv hd]
  exact feasibleCanonicalSurplusGap_eq e d

end
end NRRGProportionalCutoff
