import NRRG.Calibration.Feasible.Surplus.HigherAsymptotics

/-! Collection I — Phase III.6D.1: duality gap and equilibrium continuity. -/
namespace NRRGProportionalCutoff
noncomputable section

def feasibleCanonicalSurplusGap (e d : ℝ) : ℝ :=
  feasibleCanonicalSurplusGain e - feasibleCanonicalSurplusGain d -
    feasibleCanonicalSurplusDegree d * (e-d)

theorem feasibleCanonicalSurplusGap_eq (e d : ℝ) :
    feasibleCanonicalSurplusGap e d =
      feasibleRealSurplusRisk e (feasibleCanonicalSurplusDegree d) -
      feasibleRealSurplusRisk e (feasibleCanonicalSurplusDegree e) := by
  unfold feasibleCanonicalSurplusGap feasibleCanonicalSurplusGain
    feasibleSurplusImprovement feasibleRealSurplusRisk
  ring

theorem feasibleCanonicalSurplusGap_quadratic {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    feasibleSurplusSeparation e (feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree e)) *
      (feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree d) -
        feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree e))^2 ≤
      feasibleCanonicalSurplusGap e d := by
  obtain ⟨hs0, hs, _⟩ := feasibleCanonicalSurplusDegree_spec hd
  obtain ⟨ht0, ht, hb⟩ := feasibleCanonicalSurplusDegree_spec he
  rw [feasibleCanonicalSurplusGap_eq, feasibleRealSurplusRisk_coordinate e hs,
    feasibleRealSurplusRisk_coordinate e ht]
  exact feasibleSurplusRatioRisk_quadratic_effective he
    (show 0 < feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree e) from
      div_pos ht0 (by linarith)) (feasibleRefinedCoordinate_mem ht).2
    (feasibleRefinedCoordinate_mem hs).1 (feasibleRefinedCoordinate_mem hs).2 hb

theorem feasibleCanonicalSurplusGap_quadratic_unit {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    (feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree d) -
      feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree e))^2 ≤
      feasibleCanonicalSurplusGap e d := by
  obtain ⟨_, hs, _⟩ := feasibleCanonicalSurplusDegree_spec hd
  obtain ⟨ht0, ht, hb⟩ := feasibleCanonicalSurplusDegree_spec he
  rw [feasibleCanonicalSurplusGap_eq, feasibleRealSurplusRisk_coordinate e hs,
    feasibleRealSurplusRisk_coordinate e ht]
  exact feasibleSurplusRatioRisk_quadratic he
    (show 0 < feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree e) from
      div_pos ht0 (by linarith)) (feasibleRefinedCoordinate_mem ht).2
    (feasibleRefinedCoordinate_mem hs).1 (feasibleRefinedCoordinate_mem hs).2 hb

theorem feasibleCanonicalSurplusGap_symm (d e : ℝ) :
    feasibleCanonicalSurplusGap e d + feasibleCanonicalSurplusGap d e =
      (e-d)*(feasibleCanonicalSurplusDegree e-feasibleCanonicalSurplusDegree d) := by
  unfold feasibleCanonicalSurplusGap
  ring

theorem feasibleCanonicalSurplusDegree_stability {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    (feasibleSurplusSeparation d (feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree d)) +
      feasibleSurplusSeparation e (feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree e))) *
      (feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree e) -
        feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree d))^2 ≤
      (e-d)*(feasibleCanonicalSurplusDegree e-feasibleCanonicalSurplusDegree d) := by
  have h := add_le_add (feasibleCanonicalSurplusGap_quadratic hd he)
    (feasibleCanonicalSurplusGap_quadratic he hd)
  rw [feasibleCanonicalSurplusGap_symm] at h
  nlinarith only [h]

theorem feasibleCanonicalSurplusDegree_strictMono {d e : ℝ}
    (hd : 0 ≤ d) (hde : d < e) :
    feasibleCanonicalSurplusDegree d < feasibleCanonicalSurplusDegree e := by
  obtain ⟨hs0, hs, hb⟩ := feasibleCanonicalSurplusDegree_spec hd
  obtain ⟨ht0, ht, hc⟩ := feasibleCanonicalSurplusDegree_spec (show 0 ≤ e by linarith)
  exact feasibleRealSurplusDegree_strictMono hd hde hs0 hs ht0 ht hb hc

theorem feasibleCanonicalSurplusDegree_ordered_lipschitz {d e : ℝ}
    (hd : 0 ≤ d) (hde : d < e) :
    feasibleCanonicalSurplusDegree e-feasibleCanonicalSurplusDegree d ≤ (e-d)/2 := by
  have he : 0 ≤ e := by linarith
  let s := feasibleCanonicalSurplusDegree d
  let t := feasibleCanonicalSurplusDegree e
  have hs : 0 < s ∧ s < 1/2 := ⟨(feasibleCanonicalSurplusDegree_spec hd).1,
    (feasibleCanonicalSurplusDegree_spec hd).2.1⟩
  have ht : 0 < t ∧ t < 1/2 := ⟨(feasibleCanonicalSurplusDegree_spec he).1,
    (feasibleCanonicalSurplusDegree_spec he).2.1⟩
  have hst : s < t := feasibleCanonicalSurplusDegree_strictMono hd hde
  have hprod : 0 < (1-s)*(1-t) := mul_pos (by linarith [hs.2]) (by linarith [ht.2])
  have hprod' : (1-s)*(1-t) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show 1-s ≤ 1 by linarith [hs.1])
      (show 0 ≤ 1-t by linarith [ht.2])
    linarith [ht.1]
  have hcoord : feasibleRefinedCoordinate t-feasibleRefinedCoordinate s =
      (t-s)/((1-s)*(1-t)) := by
    unfold feasibleRefinedCoordinate
    field_simp [show 1-s ≠ 0 by linarith [hs.2], show 1-t ≠ 0 by linarith [ht.2]]
    ring
  have hle : t-s ≤ feasibleRefinedCoordinate t-feasibleRefinedCoordinate s := by
    rw [hcoord]
    apply (le_div_iff₀ hprod).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod' (sub_nonneg.mpr hst.le)
  have hsq : (t-s)^2 ≤ (feasibleRefinedCoordinate t-feasibleRefinedCoordinate s)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ feasibleRefinedCoordinate t-feasibleRefinedCoordinate s+(t-s) by linarith)]
  have h := add_le_add (feasibleCanonicalSurplusGap_quadratic_unit hd he)
    (feasibleCanonicalSurplusGap_quadratic_unit he hd)
  rw [feasibleCanonicalSurplusGap_symm] at h
  change (feasibleRefinedCoordinate s-feasibleRefinedCoordinate t)^2 +
    (feasibleRefinedCoordinate t-feasibleRefinedCoordinate s)^2 ≤ (e-d)*(t-s) at h
  have hh : (t-s)*(2*(t-s)) ≤ (t-s)*(e-d) := by nlinarith only [h, hsq]
  have hh' : 2*(t-s) ≤ e-d := by
    by_contra! hbad
    have hlt := mul_lt_mul_of_pos_left hbad (sub_pos.mpr hst)
    exact (not_lt_of_ge hh) hlt
  change t-s ≤ (e-d)/2
  linarith

theorem feasibleCanonicalSurplusDegree_lipschitz {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    |feasibleCanonicalSurplusDegree e-feasibleCanonicalSurplusDegree d| ≤ (1/2 : ℝ)*|e-d| := by
  rcases lt_trichotomy d e with h | h | h
  · rw [abs_of_pos (sub_pos.mpr (feasibleCanonicalSurplusDegree_strictMono hd h)),
      abs_of_pos (sub_pos.mpr h)]
    linarith [feasibleCanonicalSurplusDegree_ordered_lipschitz hd h]
  · subst e
    simp
  · rw [abs_of_neg (sub_neg.mpr (feasibleCanonicalSurplusDegree_strictMono he h)),
      abs_of_neg (sub_neg.mpr h)]
    linarith [feasibleCanonicalSurplusDegree_ordered_lipschitz he h]

end
end NRRGProportionalCutoff
