import NRRG.Calibration.Finite.APExpectation
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Coefficients.BinomialFactorialBridge

/-! Exact harmonic reduction of the finite AP first moment. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

theorem conditional_ap_mean_harmonic {C K m : ℕ}
    (hC : 0 < C) (hm : m ≤ K) (hK : 2 ≤ K) :
    maskMean K m (ap C) =
      ((m : ℝ) / K * harmonic K 1 +
        ((m : ℝ) * ((m : ℝ) - 1)) / ((K : ℝ) * ((K : ℝ) - 1)) *
          ((K : ℝ) - harmonic K 1)) / C := by
  classical
  let a : ℝ := (m : ℝ) / K
  let b : ℝ := (m.choose 2 : ℝ) / (K.choose 2 : ℝ)
  have hc : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  rw [conditional_ap_first_moment_exact hm]
  have hrow (r : Fin K) :
      (∑ t : Fin K,
        ((m.choose ({r,t} : Finset (Fin K)).card : ℝ) /
          (K.choose ({r,t} : Finset (Fin K)).card : ℝ)) *
          (if t ≤ r then 1 / ((C : ℝ) * ((r.val : ℝ) + 1)) else 0)) =
      ((a - b) / rank r + b) / C := by
    have hr : rank r ≠ 0 := by unfold rank; positivity
    calc
      _ = ∑ t : Fin K, ((if r = t then a - b else 0) + b * prefixWeight r t) /
          ((C : ℝ) * rank r) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [pair_inclusion_coefficient_split K m r t]
        change ((if r = t then a - b else 0) + b) * _ = _
        by_cases he : r = t
        · subst t
          simp [prefixWeight, rank]
          have hr' : (r.val : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hc, hr']
        · by_cases ht : t ≤ r
          · simp [he, ht, prefixWeight, rank]
            have hr' : (r.val : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hc, hr']
          · simp [he, ht, prefixWeight]
      _ = ((a - b) / rank r + b) / C := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, prefixWeight_total]
        have hd : (∑ t : Fin K, if r = t then a - b else 0) = a - b := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro t _ ht
            simp [Ne.symm ht]
          · simp
        rw [hd]
        field_simp [hc, hr]
  simp_rw [hrow]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hh : (∑ r : Fin K, (a - b) / rank r) = (a - b) * harmonic K 1 := by
    unfold harmonic
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [show -(1 : ℝ) = -1 by rfl, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hh]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← pair_choose_ratio_eq_factorial K m hK]
  change ((a - b) * harmonic K 1 + (K : ℝ) * b) / C =
    (a * harmonic K 1 + b * ((K : ℝ) - harmonic K 1)) / C
  ring

theorem finiteCalibrationAPMean_harmonic {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) (hK : 2 ≤ K) :
    finiteCalibrationAPMean C K =
      harmonic K 1 / (2 * (K : ℝ)) +
        ((C : ℝ) - 1) * ((K : ℝ) - harmonic K 1) /
          (3 * (K : ℝ) * ((K : ℝ) - 1)) := by
  let H := harmonic K 1
  let a : ℕ → ℝ := fun m => (m : ℝ) / K
  let b : ℕ → ℝ := fun m => ((m : ℝ) * ((m : ℝ) - 1)) / ((K : ℝ) * ((K : ℝ) - 1))
  have hs : (∑ m : Fin (C + 1), maskMean K m.val (ap C)) =
      ∑ m ∈ Finset.range (C + 1), (a m * H + b m * ((K : ℝ) - H)) / C := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro m _
    exact conditional_ap_mean_harmonic hC (le_trans (by omega : m.val ≤ C) hCK) hK
  unfold finiteCalibrationAPMean finiteCalibrationMean
  rw [hs, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have ha : (∑ m ∈ Finset.range (C + 1), a m) / ((C : ℝ) + 1) = (C : ℝ) / (2 * (K : ℝ)) :=
    hitCount_average_single_coefficient C K (by omega)
  have hb : (∑ m ∈ Finset.range (C + 1), b m) / ((C : ℝ) + 1) =
      (C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1)) :=
    hitCount_average_pair_coefficient C K hK
  have he : ((∑ m ∈ Finset.range (C + 1), a m) * H +
      (∑ m ∈ Finset.range (C + 1), b m) * ((K : ℝ) - H)) / C / ((C : ℝ) + 1) =
      (((∑ m ∈ Finset.range (C + 1), a m) / ((C : ℝ) + 1)) * H +
       ((∑ m ∈ Finset.range (C + 1), b m) / ((C : ℝ) + 1)) * ((K : ℝ) - H)) / C := by ring
  rw [he, ha, hb]
  have hc : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  change ((C : ℝ) / (2 * (K : ℝ)) * H +
      (C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1)) * ((K : ℝ) - H)) / C = _
  field_simp [hc]; ring

end
end NRRGProportionalCutoff
