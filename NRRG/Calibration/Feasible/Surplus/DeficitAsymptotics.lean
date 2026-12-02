import NRRG.Calibration.Feasible.Surplus.SharpSensitivity

/-! Collection I — Phase III.6C.3B: canonical improvement-deficit asymptotics. -/
open Filter Topology
namespace NRRGProportionalCutoff
noncomputable section

def feasibleCanonicalSurplusDeficit (d : ℝ) : ℝ :=
  d/2 - feasibleCanonicalSurplusGain d

def feasibleCanonicalSurplusCoordinate (d : ℕ) : ℝ :=
  feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree (d : ℝ))

theorem feasibleCanonicalSurplusDeficit_effective_identity (d : ℕ) :
    let u := feasibleCanonicalSurplusCoordinate d
    (1-u^2)*feasibleCanonicalSurplusDeficit (d : ℝ) =
      u+u^2-u*(1-u^2)-(1-u^2)^2/2 := by
  let u := feasibleCanonicalSurplusCoordinate d
  change (1-u^2)*feasibleCanonicalSurplusDeficit (d : ℝ) =
    u+u^2-u*(1-u^2)-(1-u^2)^2/2
  have hu : 0 < u ∧ u < 1 ∧ feasibleSurplusBalance (d : ℝ) u = 0 :=
    feasibleCanonicalSurplusCoordinate_spec d
  have ha : 1+u ≠ 0 := by linarith [hu.1]
  have hb : 1-u^2 ≠ 0 := by
    nlinarith [mul_pos hu.1 (sub_pos.mpr hu.2.1)]
  have hs := (feasibleCanonicalSurplusDegree_spec (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))).2.1
  unfold feasibleCanonicalSurplusDeficit feasibleCanonicalSurplusGain feasibleSurplusImprovement
  rw [feasibleRealSurplusRisk_coordinate _ hs]
  change (1-u^2)*((d : ℝ)/2 - -feasibleSurplusRatioRisk (d : ℝ) u) =
    u+u^2-u*(1-u^2)-(1-u^2)^2/2
  unfold feasibleSurplusRatioRisk feasibleRefinedRatioRisk
  have hbal := feasibleSurplusDeficit_identity hu.2.2
  calc
    _ = (d : ℝ)*(1-u)^2/2 + u^2-u*(1-u^2) := by
      field_simp [ha, hb]; ring
    _ = _ := by linarith only [hbal]

theorem feasibleCanonicalSurplusDeficit_effective_tendsto :
    Tendsto (fun d : ℕ => (1-feasibleCanonicalSurplusCoordinate d^2)*
      feasibleCanonicalSurplusDeficit (d : ℝ)) atTop (𝓝 2) := by
  have h := feasibleSurplusCoordinate_tendsto feasibleCanonicalSurplusCoordinate
    feasibleCanonicalSurplusCoordinate_spec
  have hc : Continuous (fun u : ℝ => u+u^2-u*(1-u^2)-(1-u^2)^2/2) := by fun_prop
  have ht := (hc.continuousAt : ContinuousAt _ (1 : ℝ)).tendsto.comp h
  have heq : (fun d : ℕ => (1-feasibleCanonicalSurplusCoordinate d^2)*
      feasibleCanonicalSurplusDeficit (d : ℝ)) =
      (fun d : ℕ => let u := feasibleCanonicalSurplusCoordinate d
        u+u^2-u*(1-u^2)-(1-u^2)^2/2) := by
    funext d
    exact feasibleCanonicalSurplusDeficit_effective_identity d
  rw [heq]
  convert ht using 1 <;> norm_num [Function.comp_def]

theorem feasibleCanonicalSurplusDeficit_squared_tendsto :
    Tendsto (fun d : ℕ => feasibleCanonicalSurplusDeficit (d : ℝ)^2/(d : ℝ))
      atTop (𝓝 (1/2)) := by
  have ht := (feasibleCanonicalSurplusDeficit_effective_tendsto.pow 2).div
    (feasibleSurplusEffectiveRank_scaled_tendsto feasibleCanonicalSurplusCoordinate
      feasibleCanonicalSurplusCoordinate_spec) (by norm_num : (8 : ℝ) ≠ 0)
  have heq : (fun d : ℕ => ((1-feasibleCanonicalSurplusCoordinate d^2)*
      feasibleCanonicalSurplusDeficit (d : ℝ))^2 /
      ((d : ℝ)*(1-feasibleCanonicalSurplusCoordinate d^2)^2)) =
      (fun d : ℕ => feasibleCanonicalSurplusDeficit (d : ℝ)^2/(d : ℝ)) := by
    funext d
    have hu := feasibleCanonicalSurplusCoordinate_spec d
    have hu0 : 0 < feasibleCanonicalSurplusCoordinate d := hu.1
    have hu1 : feasibleCanonicalSurplusCoordinate d < 1 := hu.2.1
    have hn : 1-feasibleCanonicalSurplusCoordinate d^2 ≠ 0 := by
      nlinarith [mul_pos hu0 (sub_pos.mpr hu1)]
    by_cases hd : (d : ℝ) = 0
    · simp [hd]
    · field_simp [hn, hd]
  change Tendsto (fun d : ℕ => ((1-feasibleCanonicalSurplusCoordinate d^2)*
    feasibleCanonicalSurplusDeficit (d : ℝ))^2 /
    ((d : ℝ)*(1-feasibleCanonicalSurplusCoordinate d^2)^2))
    atTop (𝓝 ((2 : ℝ)^2 / 8)) at ht
  rw [heq] at ht
  norm_num at ht ⊢
  exact ht

end
end NRRGProportionalCutoff
