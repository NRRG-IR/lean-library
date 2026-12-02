import NRRG.Calibration.Proportional.CenteredProxyBounds

/-! Phase IV.9B.2B: exact identification and uniform centered risk transfer. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

theorem calibrationJointActualResidual_variance (C K : ℕ) (s : ℝ) :
    calibrationJointVariance C K (fun _ R => ap C R - nrrg C s R) =
      finiteCalibrationResidualVariance C K s := by
  rfl

theorem calibrationJointProxyResidual_mean {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    calibrationJointMean C K (fun m R => nrrg C s R - apProxy C K m.val) =
      ((C : ℝ) / K) * (normalizedTotal C K s * hitMoment C 1 - hitMoment C 2) := by
  let b := (C : ℝ) / K
  let a := normalizedTotal C K s
  let t : Fin (C + 1) → ℝ := fun m => (m.val : ℝ) / C
  have hc : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  have ht (m : Fin (C + 1)) : (m.val : ℝ) / K = b * t m := by
    dsimp [b, t]
    field_simp [hc]
  have h (m : Fin (C + 1)) :
      maskMean K m.val (fun R => nrrg C s R - apProxy C K m.val) =
        (b * a) * t m ^ 1 - b * t m ^ 2 := by
    have hm : m.val ≤ K := (Nat.le_of_lt_succ m.isLt).trans hCK
    rw [maskMean_sub, maskMean_const hm]
    have hmean : maskMean K m.val (nrrg C s) = ((m.val : ℝ) / K) * a := by
      rw [show nrrg (K := K) C s = (fun R => ∑ r ∈ R, normalizedWeight C K s r) from
        funext (nrrg_eq_sum_normalizedWeight C s)]
      exact maskMean_weighted hm _
    rw [hmean]
    unfold apProxy
    rw [ht]
    change b * t m * a - b * t m * t m = _
    ring
  unfold calibrationJointMean
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change _ = b * (a * hitMoment C 1 - hitMoment C 2)
  unfold hitMoment
  ring

theorem calibrationJointProxyResidual_variance {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (s : ℝ) :
    calibrationJointVariance C K (fun m R => nrrg C s R - apProxy C K m.val) =
      centeredProxyRisk C K s := by
  rw [calibrationJointVariance_exact hCK, calibrationJointProxyResidual_mean hC hCK]
  rfl

theorem calibrationJointVariance_neg (C K : ℕ)
    (f : Fin (C + 1) → Finset (Fin K) → ℝ) :
    calibrationJointVariance C K (fun m R => -f m R) = calibrationJointVariance C K f := by
  have hm : calibrationJointMean C K (fun m R => -f m R) = -calibrationJointMean C K f := by
    simpa only [mul_neg_one] using calibrationJointMean_mul_const C K f (-1)
  unfold calibrationJointVariance
  rw [hm]
  congr 1
  funext m R
  ring

theorem centeredProxyRisk_sandwich {C K : ℕ}
    (hC : 0 < C) (hk : 1 < K) (hCK : C ≤ K) (s η : ℝ) (hη : 0 < η) :
    finiteCalibrationResidualVariance C K s ≤
      (1 + η) * centeredProxyRisk C K s + (1 + η⁻¹) * apErrorBound C K ∧
    centeredProxyRisk C K s ≤
      (1 + η) * finiteCalibrationResidualVariance C K s + (1 + η⁻¹) * apErrorBound C K := by
  let F : Fin (C + 1) → Finset (Fin K) → ℝ := fun _ R => ap C R - nrrg C s R
  let G : Fin (C + 1) → Finset (Fin K) → ℝ := fun m R => apProxy C K m.val - nrrg C s R
  have hf : calibrationJointVariance C K F = finiteCalibrationResidualVariance C K s := rfl
  have hg : calibrationJointVariance C K G = centeredProxyRisk C K s := by
    rw [show G = (fun m R => -(nrrg C s R - apProxy C K m.val)) by funext m R; dsimp [G]; ring]
    rw [calibrationJointVariance_neg, calibrationJointProxyResidual_variance hC hCK]
  have he : (fun m R => F m R - G m R) = (fun m R => ap C R - apProxy C K m.val) := by
    funext m R
    dsimp [F, G]
    ring
  have he' : (fun m R => G m R - F m R) = (fun m R => -(ap C R - apProxy C K m.val)) := by
    funext m R
    dsimp [F, G]
    ring
  have hp : 0 ≤ 1 + η⁻¹ := by positivity
  have hb := calibrationJointAPError_variance_le hC hk hCK
  have h1 := calibrationJointVariance_young C K F G η hη
  have h2 := calibrationJointVariance_young C K G F η hη
  rw [hf, hg, he] at h1
  rw [hf, hg, he', calibrationJointVariance_neg] at h2
  have hb' := mul_le_mul_of_nonneg_left hb hp
  constructor
  · linarith
  · linarith

end
end NRRGProportionalCutoff
