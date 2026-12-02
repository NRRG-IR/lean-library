import NRRG.Calibration.Proportional.CenteredEquilibrium

/-! Phase IV.9B.2A: centered comparison on the joint hit-count/mask law. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

def calibrationJointMean (C K : ℕ)
    (f : Fin (C + 1) → Finset (Fin K) → ℝ) : ℝ :=
  (∑ m, maskMean K m.val (f m)) / ((C : ℝ) + 1)

def calibrationJointVariance (C K : ℕ)
    (f : Fin (C + 1) → Finset (Fin K) → ℝ) : ℝ :=
  calibrationJointMean C K (fun m R => (f m R - calibrationJointMean C K f)^2)

theorem calibrationJointMean_add (C K : ℕ)
    (f g : Fin (C + 1) → Finset (Fin K) → ℝ) :
    calibrationJointMean C K (fun m R => f m R + g m R) =
      calibrationJointMean C K f + calibrationJointMean C K g := by
  simp only [calibrationJointMean, maskMean_add, Finset.sum_add_distrib, add_div]

theorem calibrationJointMean_sub (C K : ℕ)
    (f g : Fin (C + 1) → Finset (Fin K) → ℝ) :
    calibrationJointMean C K (fun m R => f m R - g m R) =
      calibrationJointMean C K f - calibrationJointMean C K g := by
  simp only [calibrationJointMean, maskMean_sub, Finset.sum_sub_distrib, sub_div]

theorem calibrationJointMean_mul_const (C K : ℕ)
    (f : Fin (C + 1) → Finset (Fin K) → ℝ) (a : ℝ) :
    calibrationJointMean C K (fun m R => f m R * a) = calibrationJointMean C K f * a := by
  unfold calibrationJointMean
  simp_rw [maskMean_mul_const]
  rw [← Finset.sum_mul]
  ring

theorem calibrationJointMean_const {C K : ℕ} (hCK : C ≤ K) (a : ℝ) :
    calibrationJointMean C K (fun _ _ => a) = a :=
  finiteCalibrationMean_const hCK a

theorem calibrationJointMean_mono (C K : ℕ)
    (f g : Fin (C + 1) → Finset (Fin K) → ℝ)
    (h : ∀ m R, f m R ≤ g m R) :
    calibrationJointMean C K f ≤ calibrationJointMean C K g := by
  unfold calibrationJointMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun m _ => maskMean_mono (fun R _ => h m R)

theorem calibrationJointVariance_exact {C K : ℕ} (hCK : C ≤ K)
    (f : Fin (C + 1) → Finset (Fin K) → ℝ) :
    calibrationJointVariance C K f = calibrationJointMean C K (fun m R => (f m R)^2) -
      (calibrationJointMean C K f)^2 := by
  unfold calibrationJointVariance
  let a := calibrationJointMean C K f
  change calibrationJointMean C K (fun m R => (f m R - a)^2) = _
  rw [show (fun m R => (f m R - a)^2) =
    (fun m R => (f m R ^ 2 - f m R * (2 * a)) + a^2) by funext m R; ring]
  rw [calibrationJointMean_add, calibrationJointMean_sub,
    calibrationJointMean_mul_const, calibrationJointMean_const hCK]
  change _ - a * (2 * a) + a^2 = _ - a^2
  ring

theorem calibrationJointVariance_le_secondMoment {C K : ℕ} (hCK : C ≤ K)
    (f : Fin (C + 1) → Finset (Fin K) → ℝ) :
    calibrationJointVariance C K f ≤ calibrationJointMean C K (fun m R => (f m R)^2) := by
  rw [calibrationJointVariance_exact hCK]
  linarith [sq_nonneg (calibrationJointMean C K f)]

theorem calibrationJointVariance_young (C K : ℕ)
    (f g : Fin (C + 1) → Finset (Fin K) → ℝ) (η : ℝ) (hη : 0 < η) :
    calibrationJointVariance C K f ≤ (1 + η) * calibrationJointVariance C K g +
      (1 + η⁻¹) * calibrationJointVariance C K (fun m R => f m R - g m R) := by
  have young (x y : ℝ) : (x + y)^2 ≤ (1 + η)*x^2 + (1 + η⁻¹)*y^2 := by
    have h : 0 ≤ (η*x-y)^2 * η⁻¹ := mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hη.le)
    have he : (η*x-y)^2 * η⁻¹ = (1+η)*x^2+(1+η⁻¹)*y^2-(x+y)^2 := by
      field_simp [hη.ne']
      ring
    linarith
  unfold calibrationJointVariance
  rw [calibrationJointMean_sub]
  calc
    _ ≤ calibrationJointMean C K (fun m R =>
        (g m R - calibrationJointMean C K g)^2 * (1+η) +
        (f m R - g m R - (calibrationJointMean C K f - calibrationJointMean C K g))^2 * (1+η⁻¹)) :=
            by
      apply calibrationJointMean_mono
      intro m R
      have h := young (g m R - calibrationJointMean C K g)
        (f m R - g m R - (calibrationJointMean C K f - calibrationJointMean C K g))
      rw [show g m R - calibrationJointMean C K g +
        (f m R - g m R - (calibrationJointMean C K f - calibrationJointMean C K g)) =
        f m R - calibrationJointMean C K f by ring] at h
      simpa only [mul_comm] using h
    _ = _ := by
      rw [calibrationJointMean_add, calibrationJointMean_mul_const, calibrationJointMean_mul_const]
      ring

theorem calibrationJointAPError_secondMoment_le {C K : ℕ}
    (hC : 0 < C) (hk : 1 < K) (hCK : C ≤ K) :
    calibrationJointMean C K (fun m R => (ap C R - apProxy C K m.val)^2) ≤ apErrorBound C K := by
  unfold calibrationJointMean
  have hn : 0 < (C : ℝ) + 1 := by positivity
  calc
    _ ≤ (∑ _m : Fin (C + 1), apErrorBound C K) / ((C : ℝ) + 1) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ =>
        conditional_ap_proxy_bound hC hk ((Nat.le_of_lt_succ m.isLt).trans hCK)) hn.le
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
      field_simp [hn.ne']

theorem calibrationJointAPError_variance_le {C K : ℕ}
    (hC : 0 < C) (hk : 1 < K) (hCK : C ≤ K) :
    calibrationJointVariance C K (fun m R => ap C R - apProxy C K m.val) ≤ apErrorBound C K :=
  (calibrationJointVariance_le_secondMoment hCK _).trans
    (calibrationJointAPError_secondMoment_le hC hk hCK)

end
end NRRGProportionalCutoff
