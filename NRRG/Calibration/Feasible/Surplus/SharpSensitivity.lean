import NRRG.Calibration.Feasible.Surplus.Convexity

/-! Collection I — Phase III.6C.3A: sharp canonical surplus sensitivity. -/
open Filter Topology
namespace NRRGProportionalCutoff
noncomputable section

theorem feasibleCanonicalSurplusCoordinate_spec (d : ℕ) :
    0 < feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree (d : ℝ)) ∧
    feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree (d : ℝ)) < 1 ∧
    feasibleSurplusBalance (d : ℝ)
      (feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree (d : ℝ))) = 0 := by
  obtain ⟨h0, h1, hb⟩ := feasibleCanonicalSurplusDegree_spec (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))
  refine ⟨?_, (feasibleRefinedCoordinate_mem h1).2, hb⟩
  unfold feasibleRefinedCoordinate
  exact div_pos h0 (by linarith)

theorem feasibleCanonicalSurplusDegree_nat_tendsto :
    Tendsto (fun d : ℕ => feasibleCanonicalSurplusDegree (d : ℝ)) atTop (𝓝 (1/2)) := by
  have h := feasibleSurplusDegree_tendsto
    (fun d : ℕ => feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree (d : ℝ)))
    feasibleCanonicalSurplusCoordinate_spec
  have heq : (fun d : ℕ => feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree (d : ℝ)) /
      (1+feasibleRefinedCoordinate (feasibleCanonicalSurplusDegree (d : ℝ)))) =
      (fun d : ℕ => feasibleCanonicalSurplusDegree (d : ℝ)) := by
    funext d
    exact feasibleRefinedInverse_coordinate
      (feasibleCanonicalSurplusDegree_spec (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))).2.1
  rw [heq] at h
  exact h

theorem feasibleCanonicalSurplusGain_marginal_tendsto :
    Tendsto (fun d : ℕ => feasibleCanonicalSurplusGain ((d : ℝ)+1) -
      feasibleCanonicalSurplusGain (d : ℝ)) atTop (𝓝 (1/2)) := by
  apply Metric.tendsto_nhds.2
  intro e he
  filter_upwards [Metric.tendsto_nhds.1 feasibleCanonicalSurplusDegree_nat_tendsto e he] with d hd
  have h0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hl := (feasibleCanonicalSurplusGain_secant h0 (show (d : ℝ) < (d : ℝ)+1 by linarith)).1
  have hu := (feasibleCanonicalSurplusGain_bounds h0 (show (d : ℝ) < (d : ℝ)+1 by linarith)).2
  have hone : (d : ℝ)+1-(d : ℝ) = 1 := by ring
  rw [hone, div_one] at hl
  rw [hone] at hu
  rw [Real.dist_eq] at hd ⊢
  rw [abs_lt] at hd ⊢
  constructor <;> linarith

theorem feasibleCanonicalSurplusGain_sensitivity_sharp {L : ℝ} (hL : L < 1 / 2) :
    ∃ d : ℕ, L < feasibleCanonicalSurplusGain ((d : ℝ)+1) -
      feasibleCanonicalSurplusGain (d : ℝ) := by
  have h := Metric.tendsto_nhds.1 feasibleCanonicalSurplusGain_marginal_tendsto
    (1/2-L) (by linarith)
  obtain ⟨d, hd⟩ := h.exists
  refine ⟨d, ?_⟩
  rw [Real.dist_eq, abs_lt] at hd
  linarith

theorem feasibleCanonicalSurplusGain_lipschitz_optimal (L : ℝ) :
    (∀ d e : ℝ, 0 ≤ d → 0 ≤ e →
      |feasibleCanonicalSurplusGain e-feasibleCanonicalSurplusGain d| ≤ L*|e-d|) ↔
      1/2 ≤ L := by
  constructor
  · intro h
    by_contra hn
    have hL : L < 1/2 := lt_of_not_ge hn
    obtain ⟨d, hd⟩ := feasibleCanonicalSurplusGain_sensitivity_sharp hL
    have h0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hp := (feasibleCanonicalSurplusGain_bounds h0 (show (d : ℝ) < (d : ℝ)+1 by linarith)).1
    have hb := h (d : ℝ) ((d : ℝ)+1) h0 (by linarith)
    have hone : (d : ℝ)+1-(d : ℝ) = 1 := by ring
    rw [abs_of_pos hp, hone, abs_one, mul_one] at hb
    linarith
  · intro h d e hd he
    exact le_trans (feasibleCanonicalSurplusGain_lipschitz hd he)
      (mul_le_mul_of_nonneg_right h (abs_nonneg _))

end
end NRRGProportionalCutoff
