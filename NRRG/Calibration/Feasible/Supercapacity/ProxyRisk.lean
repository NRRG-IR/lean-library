import NRRG.Calibration.Feasible.Supercapacity.Amplitude

/-! Collection I — Phase III.5B: exact finite supercapacity proxy risk. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

/-- Exact proxy risk when the feasible hit capacity is C. -/
theorem feasibleFullProxyMSE_supercapacity_closed {C K : ℕ}
    (hC : 0 < C) (hk : 1 < K) (hCK : C ≤ K) (s : ℝ) :
    feasibleFullProxyMSE C K s =
      ((C : ℝ) / K)^2 * (feasibleFullTotal C K s ^ 2 * hitMoment C 2 -
        2 * feasibleFullTotal C K s * hitMoment C 3 + hitMoment C 4) +
      (((C : ℝ) / K) * hitMoment C 1 - ((C : ℝ) / K)^2 * hitMoment C 2) *
        feasibleFullCorrection C K s := by
  let a := feasibleFullTotal C K s
  let b := (C : ℝ) / K
  let v := feasibleFullCorrection C K s
  let t : Fin (C + 1) → ℝ := fun m => (m.val : ℝ) / C
  have hc0 : (C : ℝ) ≠ 0 := by positivity
  have h (m : Fin (C + 1)) :
      maskMean K m.val (fun R => (fullCapacityNRRG C s R - apProxy C K m.val)^2) =
        (((b^2 * a^2) * t m ^ 2 - (2 * b^2 * a) * t m ^ 3) + b^2 * t m ^ 4) +
          ((b * v) * t m ^ 1 - (b^2 * v) * t m ^ 2) := by
    rw [feasibleFull_conditional_proxy_exact hk (le_trans (Nat.le_of_lt_succ m.isLt) hCK) s]
    have ht : (m.val : ℝ) / K = b * t m := by
      dsimp [b, t]
      field_simp [hc0]
    unfold apProxy
    rw [ht]
    change (b * t m * a - b * t m * t m)^2 +
      b * t m * (1 - b * t m) * v = _
    ring
  unfold feasibleFullProxyMSE
  have hcap : feasibleHitCapacity C K = C := min_eq_left hCK
  rw [hcap]
  change (∑ m : Fin (C + 1), maskMean K m.val
    (fun R => (fullCapacityNRRG C s R - apProxy C K m.val)^2)) /
      ((C : ℝ) + 1) = _
  rw [Finset.sum_congr rfl (fun m _ => h m)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change _ = b^2 * (a^2 * hitMoment C 2 - 2 * a * hitMoment C 3 + hitMoment C 4) +
    (b * hitMoment C 1 - b^2 * hitMoment C 2) * v
  unfold hitMoment
  change _ = b^2 * (a^2 * ((∑ m, t m ^ 2) / ((C : ℝ) + 1)) -
    2 * a * ((∑ m, t m ^ 3) / ((C : ℝ) + 1)) +
    ((∑ m, t m ^ 4) / ((C : ℝ) + 1))) +
    (b * ((∑ m, t m ^ 1) / ((C : ℝ) + 1)) -
      b^2 * ((∑ m, t m ^ 2) / ((C : ℝ) + 1))) * v
  ring

/-- Completed square without division by the second hit moment. -/
theorem feasibleFullProxyMSE_supercapacity_completed_square {C K : ℕ}
    (hC : 0 < C) (hk : 1 < K) (hCK : C ≤ K) (s : ℝ) :
    hitMoment C 2 * feasibleFullProxyMSE C K s =
      ((C : ℝ) / K)^2 *
        ((hitMoment C 2 * feasibleFullTotal C K s - hitMoment C 3)^2 +
          (hitMoment C 2 * hitMoment C 4 - hitMoment C 3 ^ 2)) +
      hitMoment C 2 * (((C : ℝ) / K) * hitMoment C 1 -
        ((C : ℝ) / K)^2 * hitMoment C 2) * feasibleFullCorrection C K s := by
  rw [feasibleFullProxyMSE_supercapacity_closed hC hk hCK]
  ring

end
end NRRGProportionalCutoff
