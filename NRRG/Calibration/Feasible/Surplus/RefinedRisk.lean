import NRRG.Calibration.Feasible.Surplus.ResidualLimits

/-! Collection I — Phase III.5F.4D.3D: pointwise refined actual-risk convergence. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology
noncomputable section

def feasibleSurplusRefinedRisk (d : ℕ) (s : ℝ) : ℝ :=
  feasibleRefinedRisk s - (d : ℝ)*s

private theorem surplus_pointwise {f : ℕ → ℝ} {l : ℝ}
    (h : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ C ≥ N, |f C-l| < e) :
    Tendsto f atTop (𝓝 l) := by
  apply Metric.tendsto_nhds.2
  intro e he
  obtain ⟨N,hN⟩ := h e he
  filter_upwards [eventually_ge_atTop N] with C hC
  rw [Real.dist_eq]
  exact hN C hC

theorem feasibleFullMSE_surplus_refined_pairwise (d : ℕ) {s t : ℝ}
    (hs : s < 1 / 2) (ht : t < 1 / 2) :
    Tendsto (fun C : ℕ => 6*(C : ℝ)*
      (feasibleFullMSE C (C+d) s - feasibleFullMSE C (C+d) t))
      atTop (𝓝 (feasibleSurplusRefinedRisk d s - feasibleSurplusRefinedRisk d t)) := by
  have hq (v : ℝ) (hv : v < 1/2) :
      Tendsto (fun C : ℕ => (C : ℝ)*(harmonic (C+d) (2*v)/harmonic C v^2))
        atTop (𝓝 ((1-v)^2/(1-2*v))) := by
    apply surplus_pointwise
    intro e he
    obtain ⟨N,hN⟩ := feasibleSurplusConcentration_uniform d (le_refl v) hv e he
    exact ⟨N, fun C hC => hN C hC v (le_refl v) (le_refl v)⟩
  have hb (v : ℝ) (hv : v < 1) :
      Tendsto (fun C : ℕ => feasibleEulerProduct (C+d) v 1 / harmonic C v)
        atTop (𝓝 (1/(1-v))) := by
    apply surplus_pointwise
    intro e he
    obtain ⟨N,hN⟩ := feasibleSurplusCompensation_uniform d (le_refl v) hv e he
    exact ⟨N, fun C hC => hN C hC v (le_refl v) (le_refl v)⟩
  have hj (v : ℝ) (hv : v < 1) :
      Tendsto (fun C : ℕ => feasibleReflectedAPReciprocal C (C+d)*
        (harmonic (C+d) (v+1)/harmonic C v)) atTop (𝓝 0) := by
    apply surplus_pointwise
    intro e he
    obtain ⟨N,hN⟩ := feasibleSurplusReciprocalResidual_uniform d (le_refl v) hv e he
    exact ⟨N, fun C hC => by simpa only [sub_zero] using hN C hC v (le_refl v) (le_refl v)⟩
  have hs' : s < 1 := by linarith
  have ht' : t < 1 := by linarith
  have ha := (feasibleSurplusAmplitude_refined d hs').sub (feasibleSurplusAmplitude_refined d ht')
  have hw := feasibleSurplusAmplitudeCoefficient_tendsto d hs' ht'
  have hQ := (feasibleSurplusConcentrationCoefficient_tendsto d).mul ((hq s hs).sub (hq t ht))
  have hB := (feasibleSurplusCompensationCoefficient_tendsto d).mul ((hb s hs').sub (hb t ht'))
  have hJ := (tendsto_const_nhds (x := (12 : ℝ))).mul ((hj s hs').sub (hj t ht'))
  have h := (((hw.mul ha).add hQ).sub hB).sub hJ
  have hlim : 1*((d : ℝ)*(1-s)-(d : ℝ)*(1-t)) +
      1*((1-s)^2/(1-2*s)-(1-t)^2/(1-2*t)) -
      1*(1/(1-s)-1/(1-t)) - 12*(0-0) =
      feasibleSurplusRefinedRisk d s - feasibleSurplusRefinedRisk d t := by
    unfold feasibleSurplusRefinedRisk feasibleRefinedRisk
    ring
  rw [hlim] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hc : (C : ℝ) ≠ 0 := by exact_mod_cast (by omega : C ≠ 0)
  rw [feasibleFullMSE_reflected_scaled_difference C (C+d) (by omega) s t]
  field_simp [hc]; ring

theorem feasibleFullMSE_surplus_refined_centered (d : ℕ) {s : ℝ}
    (hs : s < 1 / 2) :
    Tendsto (fun C : ℕ => 6*(C : ℝ)*
      (feasibleFullMSE C (C+d) s - feasibleFullMSE C (C+d) 0))
      atTop (𝓝 (feasibleSurplusRefinedRisk d s)) := by
  have h := feasibleFullMSE_surplus_refined_pairwise d hs (show (0 : ℝ) < 1/2 by norm_num)
  have hz : feasibleSurplusRefinedRisk d 0 = 0 := by
    norm_num [feasibleSurplusRefinedRisk, feasibleRefinedRisk]
  rw [hz, sub_zero] at h
  exact h

end
end NRRGProportionalCutoff
