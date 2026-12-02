import NRRG.Calibration.Feasible.Boundary.Coercivity

/-! Collection I — Phase III.5F.4B.4B: harmonic coercivity. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

theorem feasibleHarmonic_prefix_sq_le (C r : ℕ) (hr : r ≤ C) (s : ℝ) :
    harmonic r s ^ 2 ≤ (r : ℝ) * harmonic C (2*s) := by
  let w : ℕ → ℝ := fun i => ((i : ℝ)+1)^(-s)
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range r) w (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at h
  have hw (i : ℕ) : w i ^ 2 = ((i : ℝ)+1)^(-(2*s)) := by
    dsimp [w]
    rw [pow_two, ← Real.rpow_add (show 0 < (i : ℝ)+1 by positivity)]
    congr 1
    ring
  have hm : (∑ i ∈ Finset.range r, w i ^ 2) ≤ harmonic C (2*s) := by
    rw [harmonic_eq_powerSum, powerSum]
    simp only [hw]
    have hsub : Finset.range r ⊆ Finset.range C := by
      intro i hi
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hr)
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro i _ _
    positivity
  rw [harmonic_eq_powerSum, powerSum]
  change (∑ i ∈ Finset.range r, w i)^2 ≤ _
  exact h.trans (by
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_left hm (show 0 ≤ (r : ℝ) by positivity))

theorem feasibleHarmonicCompensation_sqrt_le (C : ℕ) (hC : 0 < C) (s : ℝ) :
    feasibleEulerProduct C s 1 / harmonic C s ≤
      2 * Real.sqrt ((C : ℝ) * (harmonic C (2*s) / harmonic C s^2)) := by
  have hH : 0 < harmonic C s := by
    rw [harmonic_eq_powerSum]
    exact powerSum_pos hC s
  have hQ : 0 ≤ harmonic C (2*s) := by
    rw [harmonic_eq_powerSum]
    exact (powerSum_pos hC (2*s)).le
  let q := harmonic C (2*s) / harmonic C s^2
  have hq : 0 ≤ q := div_nonneg hQ (sq_nonneg _)
  have hp : ∀ i ∈ Finset.range C, harmonic (i+1) s / harmonic C s ≤
      Real.sqrt ((i : ℝ)+1) * Real.sqrt q := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hh := feasibleHarmonic_prefix_sq_le C (i+1) (by omega : i+1 ≤ C) s
    push_cast at hh
    have hs : (harmonic (i+1) s / harmonic C s)^2 ≤ ((i : ℝ)+1)*q := by
      rw [div_pow]
      dsimp [q]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hh (sq_nonneg _)
    have ha := Real.sq_sqrt (show 0 ≤ (i : ℝ)+1 by positivity)
    have hb := Real.sq_sqrt hq
    have hc : 0 ≤ Real.sqrt ((i : ℝ)+1) * Real.sqrt q := by positivity
    have hd : (Real.sqrt ((i : ℝ)+1) * Real.sqrt q)^2 = ((i : ℝ)+1)*q := by
      rw [mul_pow, ha, hb]
    by_contra hn
    have hlt := lt_of_not_ge hn
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < harmonic (i+1) s / harmonic C s +
        Real.sqrt ((i : ℝ)+1) * Real.sqrt q by linarith)]
  have h := feasiblePrefixCompensation_le C (fun i => harmonic (i+1) s / harmonic C s) q hp
  rw [feasibleEulerProduct_one_right, Finset.sum_div]
  have he : (∑ i ∈ Finset.range C, harmonic (i+1) s / ((i : ℝ)+1) / harmonic C s) =
      ∑ i ∈ Finset.range C, harmonic (i+1) s / harmonic C s / ((i : ℝ)+1) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [div_div, div_div, mul_comm ((i : ℝ)+1)]
  rw [he, Real.sqrt_mul (show 0 ≤ (C : ℝ) by positivity)]
  simpa only [q, mul_assoc] using h

theorem feasibleCenteredAntagonistRisk_coercive (C : ℕ) (hC : 0 < C) (s : ℝ) :
    (C : ℝ) * (harmonic C (2*s) / harmonic C s^2) -
      2 * Real.sqrt ((C : ℝ) * (harmonic C (2*s) / harmonic C s^2)) ≤
      feasibleCenteredAntagonistRisk C s := by
  rw [feasibleCenteredAntagonistRisk_reflected C hC]
  linarith only [feasibleHarmonicCompensation_sqrt_le C hC s]

theorem feasibleHarmonicConcentration_sublevel (C : ℕ) (hC : 0 < C) (s M : ℝ)
    (hM : feasibleCenteredAntagonistRisk C s ≤ M) :
    (C : ℝ) * (harmonic C (2*s) / harmonic C s^2) ≤ 2*M+4 := by
  apply feasibleConcentration_le_of_sublevel
    (B := feasibleEulerProduct C s 1 / harmonic C s)
  · have hp : 0 < harmonic C (2*s) := by
      rw [harmonic_eq_powerSum]
      exact powerSum_pos hC (2*s)
    positivity
  · exact feasibleHarmonicCompensation_sqrt_le C hC s
  · rwa [← feasibleCenteredAntagonistRisk_reflected C hC]

theorem feasibleHarmonicEffectiveRank_floor (C : ℕ) (hC : 0 < C) (s : ℝ)
    (hM : feasibleCenteredAntagonistRisk C s ≤ 0) :
    (C : ℝ)/4 ≤ harmonic C s^2 / harmonic C (2*s) := by
  have hp : 0 < harmonic C (2*s) := by
    rw [harmonic_eq_powerSum]
    exact powerSum_pos hC (2*s)
  have hh : 0 < harmonic C s := by
    rw [harmonic_eq_powerSum]
    exact powerSum_pos hC s
  have h := feasibleHarmonicConcentration_sublevel C hC s 0 hM
  rw [← mul_div_assoc] at h
  have h' := (div_le_iff₀ (pow_pos hh 2)).mp h
  apply (le_div_iff₀ hp).2
  linarith

end
end NRRGProportionalCutoff
