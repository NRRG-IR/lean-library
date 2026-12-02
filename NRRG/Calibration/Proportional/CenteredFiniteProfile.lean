import NRRG.Calibration.Proportional.CenteredProxyTransfer

/-! Phase IV.9B.3A: exact finite centered variational profile.
The symmetry of the uniform hit-count law eliminates the linear
mass displacement term at every positive capacity. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

/-- Finite hit-count symmetry identifies the covariance of U and U²
with the variance of U. -/
theorem centered_hitMoment_covariance_eq {C : ℕ} (hC : 0 < C) :
    hitMoment C 3 - hitMoment C 1 * hitMoment C 2 =
      hitMoment C 2 - hitMoment C 1 ^ 2 := by
  obtain ⟨h1, h2, h3, _⟩ := hitMoment_formulas hC
  rw [h1, h2, h3]
  ring

/-- Exact finite centered floor coefficient. -/
def centeredHitFloor (C : ℕ) : ℝ :=
  hitMoment C 4 - hitMoment C 2 ^ 2 -
    (hitMoment C 2 - hitMoment C 1 ^ 2)

/-- Exact finite mass displacement coefficient. -/
def centeredHitVariance (C : ℕ) : ℝ :=
  hitMoment C 2 - hitMoment C 1 ^ 2

/-- The finite mass coefficient is strictly positive. -/
theorem centeredHitVariance_pos {C : ℕ} (hC : 0 < C) :
    0 < centeredHitVariance C := by
  obtain ⟨h1, h2, _, _⟩ := hitMoment_formulas hC
  unfold centeredHitVariance
  rw [h1, h2]
  have hp : 0 < 1 / (C : ℝ) := by positivity
  linarith

/-- Exact finite completed-square decomposition. -/
theorem centeredProxyRisk_finite_gap {C K : ℕ}
    (hC : 0 < C) (hK : 1 < K) (hCK : C ≤ K) (s : ℝ) :
    centeredProxyRisk C K s =
      ((C : ℝ) / K) ^ 2 * centeredHitFloor C +
      ((C : ℝ) / K) ^ 2 * centeredHitVariance C *
        (normalizedTotal C K s - 1) ^ 2 +
      (((C : ℝ) / K) * hitMoment C 1 -
        ((C : ℝ) / K) ^ 2 * hitMoment C 2) *
        populationCorrection C K s := by
  rw [centeredProxyRisk_closed hC hK hCK,
    centered_hitMoment_covariance_eq hC]
  unfold centeredHitFloor centeredHitVariance
  ring

/-- Nonnegativity of the finite conditional rank coefficient. -/
theorem centered_rankCoefficient_nonneg {C K : ℕ} (hCK : C ≤ K) :
    0 ≤ ((C : ℝ) / K) * hitMoment C 1 -
      ((C : ℝ) / K) ^ 2 * hitMoment C 2 := by
  have hb0 : 0 ≤ (C : ℝ) / K := by positivity
  have hb1 : (C : ℝ) / K ≤ 1 := by
    apply div_le_one_of_le₀
    · exact_mod_cast hCK
    · positivity
  have h2 := hitMoment_nonneg C 2
  have h12 : hitMoment C 2 ≤ hitMoment C 1 := hitMoment_antitone C (by decide)
  have h := (mul_le_mul_of_nonneg_right hb1 h2).trans (by simpa using h12)
  have h' := mul_nonneg hb0 (sub_nonneg.mpr h)
  nlinarith only [h']

/-- Global finite lower bound, independent of degree. -/
theorem centeredProxyRisk_finite_lower {C K : ℕ}
    (hC : 0 < C) (hK : 1 < K) (hCK : C ≤ K) (s : ℝ) :
    ((C : ℝ) / K) ^ 2 * centeredHitFloor C ≤ centeredProxyRisk C K s := by
  rw [centeredProxyRisk_finite_gap hC hK hCK]
  have hm := mul_nonneg (mul_nonneg (sq_nonneg ((C : ℝ) / K))
    (centeredHitVariance_pos hC).le) (sq_nonneg (normalizedTotal C K s - 1))
  have hv := mul_nonneg (centered_rankCoefficient_nonneg hCK)
    (populationCorrection_nonneg (C := C) hK s)
  linarith only [hm, hv]

/-- The finite mass coefficient converges to the uniform variance. -/
theorem centeredHitVariance_tendsto :
    Tendsto centeredHitVariance atTop (𝓝 (1 / 12)) := by
  obtain ⟨h1, h2, _, _⟩ := hitMoment_limits
  have h := h2.sub (h1.pow 2)
  have he : (1 / 3 : ℝ) - (1 / 2) ^ 2 = 1 / 12 := by norm_num
  rw [he] at h
  exact h

/-- The finite centered floor coefficient converges to 1/180. -/
theorem centeredHitFloor_tendsto :
    Tendsto centeredHitFloor atTop (𝓝 (1 / 180)) := by
  obtain ⟨_, h2, _, h4⟩ := hitMoment_limits
  have h := (h4.sub (h2.pow 2)).sub centeredHitVariance_tendsto
  have he : (1 / 5 : ℝ) - (1 / 3) ^ 2 - 1 / 12 = 1 / 180 := by norm_num
  rw [he] at h
  exact h

end
end NRRGProportionalCutoff
