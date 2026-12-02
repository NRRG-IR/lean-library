import NRRG.Calibration.Feasible.Risk.MSETransfer

/-! Collection I — Phase II.5: canonical negative-degree equilibrium. -/
open Filter
open scoped Topology
namespace NRRGProportionalCutoff
noncomputable section

/-- Canonical reciprocal degree in the proportional subcapacity regime. -/
def feasibleCanonicalDegree (κ : ℝ) : ℝ :=
  Real.log (3 / 4) / Real.log (1 / κ)

theorem feasibleCanonicalDegree_neg {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    feasibleCanonicalDegree κ < 0 := by
  unfold feasibleCanonicalDegree
  apply div_neg_of_neg_of_pos
  · exact Real.log_neg (by norm_num) (by norm_num)
  · apply Real.log_pos
    exact (lt_div_iff₀ hκ).2 (by simpa using hκ1)

theorem feasibleCanonicalDegree_log_identity {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) :
    feasibleCanonicalDegree κ * Real.log κ = -Real.log (3 / 4) := by
  have hl : Real.log κ ≠ 0 := ne_of_lt (Real.log_neg hκ hκ1)
  unfold feasibleCanonicalDegree
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hκ.ne', Real.log_one, zero_sub]
  field_simp [hl]

theorem feasibleCanonicalDegree_amplitude {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) :
    feasibleLimitTotal κ (feasibleCanonicalDegree κ) = 3 * κ / 4 := by
  have hs := feasibleCanonicalDegree_neg hκ hκ1
  have hl := feasibleCanonicalDegree_log_identity hκ hκ1
  rw [feasibleLimitTotal, ite_eq_left (by linarith : feasibleCanonicalDegree κ < 1)]
  have ht : 0 < 3 * κ / 4 := by positivity
  have he : Real.log (κ ^ (1 - feasibleCanonicalDegree κ)) =
      Real.log (3 * κ / 4) := by
    rw [Real.log_rpow hκ]
    have hmul : 3 * κ / 4 = κ * (3 / 4) := by ring
    rw [hmul, Real.log_mul hκ.ne' (by norm_num : (3 / 4 : ℝ) ≠ 0)]
    linarith
  have hp : 0 < κ ^ (1 - feasibleCanonicalDegree κ) := Real.rpow_pos_of_pos hκ _
  calc
    κ ^ (1 - feasibleCanonicalDegree κ) =
        Real.exp (Real.log (κ ^ (1 - feasibleCanonicalDegree κ))) :=
      (Real.exp_log hp).symm
    _ = 3 * κ / 4 := by rw [he, Real.exp_log ht]

theorem feasibleLimitSquareMass_nonneg (s : ℝ) :
    0 ≤ feasibleLimitSquareMass s := by
  unfold feasibleLimitSquareMass
  split_ifs with hs
  · norm_num
  · -- The real zeta function is nonnegative above its pole.
    have h : 1 < 2 * s := by linarith
    exact div_nonneg (le_of_lt (realZeta_pos h)) (sq_nonneg _)

theorem feasibleSubcapacityRisk_lower_bound (κ s : ℝ) :
    κ ^ 2 / 80 ≤ feasibleSubcapacityRisk κ s := by
  unfold feasibleSubcapacityRisk
  have hv := feasibleLimitSquareMass_nonneg s
  have ha := sq_nonneg (feasibleLimitTotal κ s - 3 * κ / 4)
  linarith

theorem feasibleSubcapacityRisk_canonical {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) :
    feasibleSubcapacityRisk κ (feasibleCanonicalDegree κ) = κ ^ 2 / 80 := by
  have hs := feasibleCanonicalDegree_neg hκ hκ1
  unfold feasibleSubcapacityRisk
  rw [feasibleCanonicalDegree_amplitude hκ hκ1, feasibleLimitSquareMass,
    ite_eq_left (by linarith : feasibleCanonicalDegree κ ≤ 1)]
  ring

theorem feasibleSubcapacityRisk_eq_floor_iff {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) (s : ℝ) :
    feasibleSubcapacityRisk κ s = κ ^ 2 / 80 ↔ s = feasibleCanonicalDegree κ := by
  constructor
  · intro he
    have hv := feasibleLimitSquareMass_nonneg s
    have ha := sq_nonneg (feasibleLimitTotal κ s - 3 * κ / 4)
    unfold feasibleSubcapacityRisk at he
    have hz : (feasibleLimitTotal κ s - 3 * κ / 4)^2 = 0 := by linarith
    have ham : feasibleLimitTotal κ s = 3 * κ / 4 := by
      nlinarith
    have hs : s < 1 := by
      by_contra hn
      rw [feasibleLimitTotal, ite_eq_right hn] at ham
      linarith
    have hc := feasibleCanonicalDegree_amplitude hκ hκ1
    have hcs := feasibleCanonicalDegree_neg hκ hκ1
    rw [feasibleLimitTotal, ite_eq_left hs] at ham
    rw [feasibleLimitTotal, ite_eq_left (by linarith : feasibleCanonicalDegree κ < 1)] at hc
    have hh : κ ^ (1 - s) = κ ^ (1 - feasibleCanonicalDegree κ) := ham.trans hc.symm
    have hhlog := congrArg Real.log hh
    rw [Real.log_rpow hκ, Real.log_rpow hκ] at hhlog
    have hl := ne_of_lt (Real.log_neg hκ hκ1)
    have hm : (s - feasibleCanonicalDegree κ) * Real.log κ = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hl)
  · rintro rfl
    exact feasibleSubcapacityRisk_canonical hκ hκ1

theorem feasibleSubcapacityRisk_canonical_strict {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) {s : ℝ} (hs : s ≠ feasibleCanonicalDegree κ) :
    feasibleSubcapacityRisk κ (feasibleCanonicalDegree κ) < feasibleSubcapacityRisk κ s := by
  rw [feasibleSubcapacityRisk_canonical hκ hκ1]
  exact lt_of_le_of_ne (feasibleSubcapacityRisk_lower_bound κ s)
    (fun he => hs ((feasibleSubcapacityRisk_eq_floor_iff hκ hκ1 s).mp he.symm))

theorem feasibleSubcapacityRisk_zero (κ : ℝ) :
    feasibleSubcapacityRisk κ 0 = κ ^ 2 / 30 := by
  norm_num [feasibleSubcapacityRisk, feasibleLimitTotal, feasibleLimitSquareMass, Real.rpow_one];
    ring

theorem feasibleSubcapacityRisk_canonical_ratio {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) :
    feasibleSubcapacityRisk κ (feasibleCanonicalDegree κ) / feasibleSubcapacityRisk κ 0 = 3 / 8 :=
        by
  rw [feasibleSubcapacityRisk_canonical hκ hκ1, feasibleSubcapacityRisk_zero]
  field_simp [hκ.ne']; ring

theorem feasibleSubcapacityRisk_canonical_improvement {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) :
    1 - feasibleSubcapacityRisk κ (feasibleCanonicalDegree κ) / feasibleSubcapacityRisk κ 0 =
        5 / 8 := by
  rw [feasibleSubcapacityRisk_canonical_ratio hκ hκ1]
  norm_num

end
end NRRGProportionalCutoff
