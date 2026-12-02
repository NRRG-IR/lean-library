import NRRG.Calibration.Feasible.Surplus.DeficitAsymptotics

/-! Collection I — Phase III.6C.3C: constant-order improvement asymptotics. -/
open Filter Topology
namespace NRRGProportionalCutoff
noncomputable section

theorem feasibleCanonicalSurplusDeficit_effective_correction :
    Tendsto (fun d : ℕ => feasibleCanonicalSurplusDeficit (d : ℝ) -
      2/(1-feasibleCanonicalSurplusCoordinate d^2)) atTop (𝓝 (-5/2)) := by
  have h := feasibleSurplusCoordinate_tendsto feasibleCanonicalSurplusCoordinate
    feasibleCanonicalSurplusCoordinate_spec
  have hc : ContinuousAt (fun u : ℝ => (u^3-u^2-5*u-5)/(2*(1+u))) 1 := by
    apply ContinuousAt.div₀
    · fun_prop
    · fun_prop
    · norm_num
  have ht := hc.tendsto.comp h
  have heq : (fun d : ℕ => feasibleCanonicalSurplusDeficit (d : ℝ) -
      2/(1-feasibleCanonicalSurplusCoordinate d^2)) =
      (fun d : ℕ => let u := feasibleCanonicalSurplusCoordinate d
        (u^3-u^2-5*u-5)/(2*(1+u))) := by
    funext d
    let u := feasibleCanonicalSurplusCoordinate d
    have hu : 0 < u ∧ u < 1 ∧ feasibleSurplusBalance (d : ℝ) u = 0 :=
      feasibleCanonicalSurplusCoordinate_spec d
    have ha : 1+u ≠ 0 := by linarith [hu.1]
    have hb : 1-u^2 ≠ 0 := by
      nlinarith [mul_pos hu.1 (sub_pos.mpr hu.2.1)]
    have hi := feasibleCanonicalSurplusDeficit_effective_identity d
    change (1-u^2)*feasibleCanonicalSurplusDeficit (d : ℝ) = u+u^2-u*(1-u^2)-(1-u^2)^2/2 at hi
    change feasibleCanonicalSurplusDeficit (d : ℝ) - 2/(1-u^2) = (u^3-u^2-5*u-5)/(2*(1+u))
    have hh := (eq_div_iff hb).2 ((mul_comm _ _).trans hi)
    rw [hh]
    field_simp [ha, hb]; ring
  rw [heq]
  convert ht using 1 <;> norm_num [Function.comp_def]

theorem feasibleCanonicalSurplusEffective_sqrt_correction :
    Tendsto (fun d : ℕ => 2/(1-feasibleCanonicalSurplusCoordinate d^2) -
      Real.sqrt ((d : ℝ)/2)) atTop (𝓝 1) := by
  let u := feasibleCanonicalSurplusCoordinate
  have hu := feasibleSurplusCoordinate_tendsto u feasibleCanonicalSurplusCoordinate_spec
  have hc : ContinuousAt (fun x : ℝ =>
      -(x^5+3*x^4+2*x^3-4*x^2-9*x-9)/(2*(1+x))) 1 := by
    apply ContinuousAt.div₀
    · fun_prop
    · fun_prop
    · norm_num
  have hp := hc.tendsto.comp hu
  have hp' : Tendsto (fun d : ℕ =>
      -(u d^5+3*u d^4+2*u d^3-4*u d^2-9*u d-9)/(2*(1+u d)))
      atTop (𝓝 4) := by
    convert hp using 1 <;> norm_num [Function.comp_def]
  have hscaled := feasibleSurplusEffectiveRank_scaled_tendsto u
    feasibleCanonicalSurplusCoordinate_spec
  have hh : Tendsto (fun d : ℕ => (d : ℝ)*(1-u d^2)^2/2) atTop (𝓝 4) := by
    convert hscaled.div_const 2 using 1; norm_num
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hh
  have hs' : Tendsto (fun d : ℕ => Real.sqrt ((d : ℝ)/2)*(1-u d^2)) atTop (𝓝 2) := by
    have heq : (fun d : ℕ => Real.sqrt ((d : ℝ)/2)*(1-u d^2)) =
        (fun d : ℕ => Real.sqrt ((d : ℝ)*(1-u d^2)^2/2)) := by
      funext d
      have h : 0 < u d ∧ u d < 1 ∧ feasibleSurplusBalance (d : ℝ) (u d) = 0 :=
        feasibleCanonicalSurplusCoordinate_spec d
      have hn : 0 ≤ 1-u d^2 := by
        nlinarith [mul_pos h.1 (sub_pos.mpr h.2.1)]
      rw [show (d : ℝ)*(1-u d^2)^2/2 = ((d : ℝ)/2)*(1-u d^2)^2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hn]
    rw [heq]
    change Tendsto (fun d : ℕ => Real.sqrt ((d : ℝ)*(1-u d^2)^2/2)) atTop (𝓝 (Real.sqrt 4)) at hs
    have hs4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hs4] at hs
    exact hs
  have ht := hp'.div (tendsto_const_nhds.add hs' : Tendsto
    (fun d : ℕ => 2+Real.sqrt ((d : ℝ)/2)*(1-u d^2)) atTop (𝓝 (2+2)))
    (by norm_num : (2+2 : ℝ) ≠ 0)
  have heq : (fun d : ℕ => 2/(1-u d^2)-Real.sqrt ((d : ℝ)/2)) =
      (fun d : ℕ => (-(u d^5+3*u d^4+2*u d^3-4*u d^2-9*u d-9)/(2*(1+u d))) /
        (2+Real.sqrt ((d : ℝ)/2)*(1-u d^2))) := by
    funext d
    let x := u d
    let r := Real.sqrt ((d : ℝ)/2)
    have h : 0 < x ∧ x < 1 ∧ feasibleSurplusBalance (d : ℝ) x = 0 :=
      feasibleCanonicalSurplusCoordinate_spec d
    have ha : 0 < 1-x^2 := by nlinarith [mul_pos h.1 (sub_pos.mpr h.2.1)]
    have hb : 0 < 1+x := by linarith [h.1]
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r^2 = (d : ℝ)/2 := Real.sq_sqrt (by positivity)
    have hc : 0 < 2+r*(1-x^2) := by nlinarith [mul_nonneg hr ha.le]
    have hbal := feasibleSurplusDeficit_identity h.2.2
    change 2/(1-x^2)-r =
      (-(x^5+3*x^4+2*x^3-4*x^2-9*x-9)/(2*(1+x))) / (2+r*(1-x^2))
    apply (eq_div_iff hc.ne').2
    calc
      _ = (4-r^2*(1-x^2)^2)/(1-x^2) := by field_simp [ha.ne']; ring
      _ = (4-(2*x-(1-x^2)^2)*(1+x)^2/2)/(1-x^2) := by
        rw [hr2, show (d : ℝ)/2*(1-x^2)^2 = ((d : ℝ)*(1-x)^2)*(1+x)^2/2 by ring, hbal]
      _ = _ := by field_simp [ha.ne', hb.ne']; ring
  change Tendsto (fun d : ℕ => 2/(1-u d^2)-Real.sqrt ((d : ℝ)/2)) atTop (𝓝 1)
  rw [heq]
  convert ht using 1; norm_num

theorem feasibleCanonicalSurplusDeficit_sqrt_correction :
    Tendsto (fun d : ℕ => feasibleCanonicalSurplusDeficit (d : ℝ) -
      Real.sqrt ((d : ℝ)/2)) atTop (𝓝 (-3/2)) := by
  have h := feasibleCanonicalSurplusDeficit_effective_correction.add
    feasibleCanonicalSurplusEffective_sqrt_correction
  convert h using 1
  · funext d; ring
  · norm_num

theorem feasibleCanonicalSurplusGain_sqrt_correction :
    Tendsto (fun d : ℕ => feasibleCanonicalSurplusGain (d : ℝ) -
      (d : ℝ)/2 + Real.sqrt ((d : ℝ)/2)) atTop (𝓝 (3/2)) := by
  have h := feasibleCanonicalSurplusDeficit_sqrt_correction.neg
  convert h using 1
  · funext d; unfold feasibleCanonicalSurplusDeficit; ring
  · norm_num

end
end NRRGProportionalCutoff
