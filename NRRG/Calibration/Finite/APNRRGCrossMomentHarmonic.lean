import NRRG.Calibration.Finite.APNRRGCrossMomentRows

/-! Harmonic contraction and exact hit-count averaging of the mixed moment. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

/-- Cumulative harmonic interaction, expressed in the existing prefix geometry. -/
def crossMomentHarmonicInteraction (K : ℕ) (s : ℝ) : ℝ :=
  ∑ r : Fin K, crossMomentPrefix (fun t => rank t ^ (-s)) r / rank r

/-- The normalized prefix is the raw prefix divided by the capacity harmonic sum. -/
theorem crossMomentPrefix_normalized {C K : ℕ} (hCK : C ≤ K)
    (s : ℝ) (r : Fin K) :
    crossMomentPrefix (normalizedWeight C K s) r =
      crossMomentPrefix (fun t => rank t ^ (-s)) r / harmonic C s := by
  unfold crossMomentPrefix normalizedWeight
  rw [Nat.min_eq_left hCK, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Exact conditional harmonic mixed moment. -/
theorem conditional_ap_nrrg_cross_moment_harmonic {C K m : ℕ}
    (hm : m ≤ K) (hCK : C ≤ K) (s : ℝ) :
    maskMean K m (fun R => ap C R * nrrg C s R) =
      (crossMomentInclusion K m 3 * (K : ℝ) * harmonic K s +
        (crossMomentInclusion K m 2 - crossMomentInclusion K m 3) *
          (harmonic K s + crossMomentHarmonicInteraction K s + harmonic K 1 * harmonic K s) +
        (crossMomentInclusion K m 1 - 3 * crossMomentInclusion K m 2 +
          2 * crossMomentInclusion K m 3) * harmonic K (s + 1)) /
        ((C : ℝ) * harmonic C s) := by
  let q := crossMomentInclusion K m
  let H := harmonic K s
  let D := harmonic C s
  have hw : (∑ u : Fin K, normalizedWeight C K s u) = H / D := by
    simp only [normalizedWeight, Nat.min_eq_left hCK, ← Finset.sum_div]
    rfl
  rw [conditional_ap_nrrg_cross_moment_rows hm s, hw]
  simp_rw [crossMomentPrefix_normalized hCK s]
  simp only [normalizedWeight, Nat.min_eq_left hCK]
  calc
    _ = (∑ r : Fin K, (q 3 * H + (q 2 - q 3) * rank r ^ (-s) +
        (q 2 - q 3) * (crossMomentPrefix (fun t => rank t ^ (-s)) r / rank r) +
        (q 2 - q 3) * (H * rank r ^ (-(1 : ℝ))) +
        (q 1 - 3 * q 2 + 2 * q 3) * rank r ^ (-(s + 1)))) / ((C : ℝ) * D) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r _
      have hr : 0 < rank r := by unfold rank; positivity
      have hp : rank r ^ (-(s + 1)) = rank r ^ (-s) * (rank r)⁻¹ := by
        rw [show -(s + 1) = -s + (-1) by ring, Real.rpow_add hr, Real.rpow_neg_one]
      rw [hp, Real.rpow_neg_one]
      change (rank r * (q 3 * (H / D) + (q 2 - q 3) * (rank r ^ (-s) / D)) +
        (q 2 - q 3) * (crossMomentPrefix (fun t => rank t ^ (-s)) r / D) +
        ((q 2 - q 3) * (H / D) + (q 1 - 3 * q 2 + 2 * q 3) * (rank r ^ (-s) / D))) /
        ((C : ℝ) * rank r) = _
      simp only [div_eq_mul_inv, mul_inv_rev]
      have hh : rank r * (rank r)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr)
      linear_combination (q 3 * H * D⁻¹ * (C : ℝ)⁻¹ + (q 2 - q 3) * rank r ^ (-s) * D⁻¹ *
          (C : ℝ)⁻¹) * hh
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (q 3 * ((K : ℝ) * H) + (q 2 - q 3) * harmonic K s +
        (q 2 - q 3) * crossMomentHarmonicInteraction K s +
        (q 2 - q 3) * (H * harmonic K 1) +
        (q 1 - 3 * q 2 + 2 * q 3) * harmonic K (s + 1)) / ((C : ℝ) * D) = _
      dsimp only [q, H, D]
      ring

/-- Hockey-stick identity, including containment sizes exceeding the capacity. -/
theorem crossMoment_sum_choose (C d : ℕ) :
    (∑ m ∈ Finset.range (C + 1), m.choose d) = (C + 1).choose (d + 1) := by
  induction C with
  | zero =>
    cases d with
    | zero => simp
    | succ d =>
      simp [Nat.choose_eq_zero_of_lt (show 1 < d + 1 + 1 by omega)]
  | succ C ih =>
    rw [Finset.sum_range_succ, ih]
    rw [Nat.add_comm ((C + 1).choose (d + 1)) ((C + 1).choose d)]
    exact (Nat.choose_succ_succ (C + 1) d).symm

/-- Unconditional containment probability in binomial form. -/
def crossMomentAverageInclusion (C K d : ℕ) : ℝ :=
  ((C + 1).choose (d + 1) : ℝ) / (((C : ℝ) + 1) * (K.choose d : ℝ))

theorem crossMoment_average_inclusion (C K d : ℕ) :
    (∑ m ∈ Finset.range (C + 1), crossMomentInclusion K m d) / ((C : ℝ) + 1) =
      crossMomentAverageInclusion C K d := by
  unfold crossMomentInclusion crossMomentAverageInclusion
  rw [← Finset.sum_div, ← Nat.cast_sum, crossMoment_sum_choose, div_div]
  rw [mul_comm (K.choose d : ℝ) ((C : ℝ) + 1)]

/-- Exact unconditional mixed moment with no hit-count enumeration. -/
theorem finiteCalibrationAPNRRGCrossMoment_harmonic {C K : ℕ}
    (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationAPNRRGCrossMoment C K s =
      (crossMomentAverageInclusion C K 3 * (K : ℝ) * harmonic K s +
        (crossMomentAverageInclusion C K 2 - crossMomentAverageInclusion C K 3) *
          (harmonic K s + crossMomentHarmonicInteraction K s + harmonic K 1 * harmonic K s) +
        (crossMomentAverageInclusion C K 1 - 3 * crossMomentAverageInclusion C K 2 +
          2 * crossMomentAverageInclusion C K 3) * harmonic K (s + 1)) /
        ((C : ℝ) * harmonic C s) := by
  let q := crossMomentInclusion K
  let X := (K : ℝ) * harmonic K s
  let Y := harmonic K s + crossMomentHarmonicInteraction K s + harmonic K 1 * harmonic K s
  let Z := harmonic K (s + 1)
  let D := (C : ℝ) * harmonic C s
  have hs : (∑ m : Fin (C + 1), maskMean K m.val (fun R => ap C R * nrrg C s R)) =
      ∑ m ∈ Finset.range (C + 1), (q m 3 * X + (q m 2 - q m 3) * Y +
        (q m 1 - 3 * q m 2 + 2 * q m 3) * Z) / D := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro m _
    rw [conditional_ap_nrrg_cross_moment_harmonic (le_trans (by omega : m.val ≤ C) hCK) hCK s]
    dsimp only [q, X, Y, Z, D]
    ring
  unfold finiteCalibrationAPNRRGCrossMoment finiteCalibrationMean
  rw [hs, ← Finset.sum_div]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  let S := fun d => ∑ m ∈ Finset.range (C + 1), q m d
  calc
    _ = ((S 3 / ((C : ℝ) + 1)) * X +
        (S 2 / ((C : ℝ) + 1) - S 3 / ((C : ℝ) + 1)) * Y +
        (S 1 / ((C : ℝ) + 1) - 3 * (S 2 / ((C : ℝ) + 1)) +
          2 * (S 3 / ((C : ℝ) + 1))) * Z) / D := by
      dsimp only [S]
      ring
    _ = _ := by
      dsimp only [S, q]
      simp_rw [crossMoment_average_inclusion]
      dsimp only [X, Y, Z, D]
      ring

end
end NRRGProportionalCutoff
