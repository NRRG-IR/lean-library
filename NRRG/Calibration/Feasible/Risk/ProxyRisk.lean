import NRRG.Calibration.Feasible.Harmonic.Concentration

/-! Finite full-capacity proxy risk under the unified feasible law. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

def feasibleFullMSE (C K : ℕ) (s : ℝ) : ℝ :=
  feasibleCalibrationMean C K (fun R => (fullCapacityNRRG C s R - ap C R)^2)

def feasibleFullProxyMSE (C K : ℕ) (s : ℝ) : ℝ :=
  (∑ m : Fin (feasibleHitCapacity C K + 1), maskMean K m.val
    (fun R => (fullCapacityNRRG C s R - apProxy C K m.val)^2)) /
    ((feasibleHitCapacity C K : ℝ) + 1)

def feasibleFullTotal (C K : ℕ) (s : ℝ) : ℝ :=
  ∑ r : Fin K, feasibleScoreWeight C s r

def feasibleFullSquareMass (C K : ℕ) (s : ℝ) : ℝ :=
  ∑ r : Fin K, (feasibleScoreWeight C s r)^2

def feasibleFullCorrection (C K : ℕ) (s : ℝ) : ℝ :=
  ((K : ℝ) / ((K : ℝ) - 1)) *
    (feasibleFullSquareMass C K s - feasibleFullTotal C K s ^ 2 / K)

theorem feasibleFullNRRG_eq_weighted {K : ℕ} (C : ℕ) (s : ℝ)
    (R : Finset (Fin K)) :
    fullCapacityNRRG C s R = ∑ r ∈ R, feasibleScoreWeight C s r := by
  unfold fullCapacityNRRG feasibleScoreWeight
  rw [Finset.sum_div]

theorem feasibleFullTotal_eq (C K : ℕ) (s : ℝ) :
    feasibleFullTotal C K s = harmonic K s / harmonic C s := by
  unfold feasibleFullTotal feasibleScoreWeight harmonic
  rw [← Finset.sum_div]

theorem feasibleFull_conditional_proxy_exact {C K m : ℕ}
    (hk : 1 < K) (hm : m ≤ K) (s : ℝ) :
    maskMean K m (fun R => (fullCapacityNRRG C s R - apProxy C K m)^2) =
      (((m : ℝ) / K) * feasibleFullTotal C K s - apProxy C K m)^2 +
      ((m : ℝ) / K) * (1 - (m : ℝ) / K) * feasibleFullCorrection C K s := by
  let f : Finset (Fin K) → ℝ := fun R => ∑ r ∈ R, feasibleScoreWeight C s r
  have hf : fullCapacityNRRG (K := K) C s = f :=
    funext (feasibleFullNRRG_eq_weighted C s)
  rw [show (fun R : Finset (Fin K) => (fullCapacityNRRG C s R - apProxy C K m)^2) =
    (fun R => (f R - apProxy C K m)^2) from by rw [hf]]
  rw [maskMean_centered_square hm]
  have hmean : maskMean K m f = ((m : ℝ) / K) * feasibleFullTotal C K s :=
    maskMean_weighted hm _
  have hcenter : maskMean K m (fun R => (f R - maskMean K m f)^2) =
      maskMean K m (fun R => f R ^ 2) - (maskMean K m f)^2 := by
    have h := maskMean_centered_square hm f 0
    simp only [sub_zero] at h
    linarith
  rw [hcenter, hmean]
  have hv := maskMean_weighted_variance_closed hk hm (feasibleScoreWeight (K := K) C s)
  change maskMean K m (fun R => f R ^ 2) -
    (((m : ℝ) / K) * feasibleFullTotal C K s)^2 =
    ((m : ℝ) / K) * (1 - (m : ℝ) / K) *
      ((K : ℝ) / ((K : ℝ) - 1)) *
      (feasibleFullSquareMass C K s - feasibleFullTotal C K s ^ 2 / K) at hv
  rw [hv]
  unfold feasibleFullCorrection
  ring

theorem feasibleFullProxyMSE_subcapacity_closed {C K : ℕ}
    (hk : 1 < K) (hKC : K ≤ C) (s : ℝ) :
    feasibleFullProxyMSE C K s =
      feasibleFullTotal C K s ^ 2 * hitMoment K 2 -
      2 * feasibleFullTotal C K s * ((K : ℝ) / C) * hitMoment K 3 +
      ((K : ℝ) / C)^2 * hitMoment K 4 +
      (hitMoment K 1 - hitMoment K 2) * feasibleFullCorrection C K s := by
  let a := feasibleFullTotal C K s
  let b := (K : ℝ) / C
  let v := feasibleFullCorrection C K s
  let t : Fin (K + 1) → ℝ := fun m => (m.val : ℝ) / K
  have hk0 : (K : ℝ) ≠ 0 := by positivity
  have h (m : Fin (K + 1)) :
      maskMean K m.val (fun R => (fullCapacityNRRG C s R - apProxy C K m.val)^2) =
        ((a^2 * t m ^ 2 - (2 * a * b) * t m ^ 3) + b^2 * t m ^ 4) +
          (v * t m ^ 1 - v * t m ^ 2) := by
    rw [feasibleFull_conditional_proxy_exact hk (Nat.le_of_lt_succ m.isLt) s]
    have ht : (m.val : ℝ) / C = b * t m := by
      dsimp [b, t]
      field_simp [hk0]
    unfold apProxy
    rw [ht]
    change (t m * a - t m * (b * t m))^2 + t m * (1 - t m) * v = _
    ring
  unfold feasibleFullProxyMSE
  have hcap : feasibleHitCapacity C K = K := min_eq_right hKC
  rw [hcap]
  change (∑ m : Fin (K + 1), maskMean K m.val
    (fun R => (fullCapacityNRRG C s R - apProxy C K m.val)^2)) /
      ((K : ℝ) + 1) = _
  rw [Finset.sum_congr rfl (fun m _ => h m)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change _ = a^2 * hitMoment K 2 - 2 * a * b * hitMoment K 3 +
    b^2 * hitMoment K 4 + (hitMoment K 1 - hitMoment K 2) * v
  unfold hitMoment
  change _ = a^2 * ((∑ m, t m ^ 2) / ((K : ℝ) + 1)) -
    2 * a * b * ((∑ m, t m ^ 3) / ((K : ℝ) + 1)) +
    b^2 * ((∑ m, t m ^ 4) / ((K : ℝ) + 1)) +
    (((∑ m, t m ^ 1) / ((K : ℝ) + 1)) -
      ((∑ m, t m ^ 2) / ((K : ℝ) + 1))) * v
  ring

end
end NRRGProportionalCutoff
