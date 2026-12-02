import NRRG.Calibration.Feasible.Surplus.Equivalence

/-! Collection I — Phase III.6C.1: real-surplus improvement and strict secants. -/
namespace NRRGProportionalCutoff
noncomputable section

/-- Real-surplus extension of the refined degree risk. -/
def feasibleRealSurplusRisk (d s : ℝ) : ℝ := feasibleRefinedRisk s - d*s

/-- Improvement relative to degree zero, evaluated at a supplied degree. -/
def feasibleSurplusImprovement (d s : ℝ) : ℝ := -feasibleRealSurplusRisk d s

theorem feasibleRealSurplusRisk_nat (d : ℕ) (s : ℝ) :
    feasibleRealSurplusRisk (d : ℝ) s = feasibleSurplusRefinedRisk d s := rfl

theorem feasibleRealSurplusRisk_coordinate (d : ℝ) {s : ℝ} (hs : s < 1 / 2) :
    feasibleRealSurplusRisk d s = feasibleSurplusRatioRisk d (feasibleRefinedCoordinate s) := by
  unfold feasibleRealSurplusRisk feasibleSurplusRatioRisk
  rw [feasibleRefinedRisk_coordinate hs]
  have h := feasibleRefinedInverse_coordinate hs
  unfold feasibleRefinedInverse at h
  rw [mul_div_assoc, h]

theorem feasibleRealSurplusDegree_strictMin {d s t : ℝ}
    (hd : 0 ≤ d) (hs0 : 0 < s) (hs : s < 1 / 2) (ht : t < 1 / 2)
    (he : feasibleSurplusBalance d (feasibleRefinedCoordinate s) = 0)
    (hne : t ≠ s) : feasibleRealSurplusRisk d s < feasibleRealSurplusRisk d t := by
  have hn : feasibleRefinedCoordinate t ≠ feasibleRefinedCoordinate s := by
    intro h
    apply hne
    rw [← feasibleRefinedInverse_coordinate ht, h, feasibleRefinedInverse_coordinate hs]
  obtain ⟨hv0,hv1⟩ := feasibleRefinedCoordinate_mem ht
  have hq := feasibleSurplusRatioRisk_quadratic_strong hd
    (show 0 < feasibleRefinedCoordinate s from div_pos hs0 (by linarith))
    (feasibleRefinedCoordinate_mem hs).2 hv0 hv1 he
  have hp : 0 < (1+d/8)*(feasibleRefinedCoordinate t-feasibleRefinedCoordinate s)^2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  rw [feasibleRealSurplusRisk_coordinate d hs, feasibleRealSurplusRisk_coordinate d ht]
  linarith

theorem feasibleRealSurplusDegree_strictMono {d e s t : ℝ}
    (hd : 0 ≤ d) (hde : d < e) (hs0 : 0 < s) (hs : s < 1 / 2)
    (ht0 : 0 < t) (ht : t < 1 / 2)
    (he : feasibleSurplusBalance d (feasibleRefinedCoordinate s) = 0)
    (hf : feasibleSurplusBalance e (feasibleRefinedCoordinate t) = 0) : s < t := by
  have h := feasibleSurplusEquilibrium_strictMono hd hde
    (show 0 < feasibleRefinedCoordinate s from div_pos hs0 (by linarith))
    (feasibleRefinedCoordinate_mem hs).2
    (show 0 < feasibleRefinedCoordinate t from div_pos ht0 (by linarith))
    (feasibleRefinedCoordinate_mem ht).2 he hf
  unfold feasibleRefinedCoordinate at h
  have hh := (div_lt_div_iff₀ (show 0 < 1-s by linarith) (show 0 < 1-t by linarith)).1 h
  nlinarith only [hh]

theorem feasibleSurplusImprovement_secant {d e s t : ℝ}
    (hd : 0 ≤ d) (hde : d < e) (hs0 : 0 < s) (hs : s < 1 / 2)
    (ht0 : 0 < t) (ht : t < 1 / 2)
    (he : feasibleSurplusBalance d (feasibleRefinedCoordinate s) = 0)
    (hf : feasibleSurplusBalance e (feasibleRefinedCoordinate t) = 0) :
    s < (feasibleSurplusImprovement e t-feasibleSurplusImprovement d s)/(e-d) ∧
    (feasibleSurplusImprovement e t-feasibleSurplusImprovement d s)/(e-d) < t := by
  have hst := feasibleRealSurplusDegree_strictMono hd hde hs0 hs ht0 ht he hf
  have h₁ := feasibleRealSurplusDegree_strictMin hd hs0 hs ht he hst.ne'
  have h₂ := feasibleRealSurplusDegree_strictMin (show 0 ≤ e by linarith) ht0 ht hs hf hst.ne
  unfold feasibleRealSurplusRisk at h₁ h₂
  constructor
  · apply (lt_div_iff₀ (sub_pos.mpr hde)).2
    unfold feasibleSurplusImprovement feasibleRealSurplusRisk
    nlinarith only [h₂]
  · apply (div_lt_iff₀ (sub_pos.mpr hde)).2
    unfold feasibleSurplusImprovement feasibleRealSurplusRisk
    nlinarith only [h₁]

theorem feasibleSurplusImprovement_strictMono {d e s t : ℝ}
    (hd : 0 ≤ d) (hde : d < e) (hs0 : 0 < s) (hs : s < 1 / 2)
    (ht0 : 0 < t) (ht : t < 1 / 2)
    (he : feasibleSurplusBalance d (feasibleRefinedCoordinate s) = 0)
    (hf : feasibleSurplusBalance e (feasibleRefinedCoordinate t) = 0) :
    feasibleSurplusImprovement d s < feasibleSurplusImprovement e t := by
  have h := (feasibleSurplusImprovement_secant hd hde hs0 hs ht0 ht he hf).1
  have hp := (lt_div_iff₀ (sub_pos.mpr hde)).1 h
  linarith [mul_pos hs0 (sub_pos.mpr hde)]

end
end NRRGProportionalCutoff
