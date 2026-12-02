import NRRG.Calibration.Finite.NRRGMoments

/-! Exact mixed moments and covariance under the finite calibration law. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

/-- The mixed analogue of `maskMean_polynomial_square`. -/
theorem maskMean_polynomial_product {K m : ℕ} (hm : m ≤ K)
    {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → Finset (Fin K)) (B : κ → Finset (Fin K))
    (w : ι → ℝ) (v : κ → ℝ) :
    maskMean K m (fun R =>
      (∑ i ∈ I, (if A i ⊆ R then 1 else 0) * w i) *
      (∑ j ∈ J, (if B j ⊆ R then 1 else 0) * v j)) =
      ∑ i ∈ I, ∑ j ∈ J,
        ((m.choose (A i ∪ B j).card : ℝ) / (K.choose (A i ∪ B j).card : ℝ)) *
          (w i * v j) := by
  classical
  have hs (R : Finset (Fin K)) :
      (∑ i ∈ I, (if A i ⊆ R then 1 else 0) * w i) *
      (∑ j ∈ J, (if B j ⊆ R then 1 else 0) * v j) =
      ∑ i ∈ I, ∑ j ∈ J,
        (if A i ∪ B j ⊆ R then 1 else 0) * (w i * v j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_mul_mul_comm, containment_mul]
  conv_lhs => rw [show (fun R =>
      (∑ i ∈ I, (if A i ⊆ R then 1 else 0) * w i) *
      (∑ j ∈ J, (if B j ⊆ R then 1 else 0) * v j)) =
      _ from funext hs]
  simp only [maskMean_sum, maskMean_mul_const, maskMean_contains_choose hm]

/-- AP times NRRG, expressed using containment of at most three ranks. -/
theorem conditional_ap_nrrg_cross_moment_exact {C K m : ℕ}
    (hm : m ≤ K) (s : ℝ) :
    maskMean K m (fun R => ap C R * nrrg C s R) =
      ∑ p : Fin K × Fin K, ∑ u : Fin K,
        ((m.choose (({p.1,p.2} : Finset (Fin K)) ∪ {u}).card : ℝ) /
          (K.choose (({p.1,p.2} : Finset (Fin K)) ∪ {u}).card : ℝ)) *
        ((if p.2 ≤ p.1 then 1 / ((C : ℝ) * ((p.1.val : ℝ) + 1)) else 0) *
          normalizedWeight C K s u) := by
  classical
  have ha (R : Finset (Fin K)) : ap C R =
      ∑ p : Fin K × Fin K,
        (if ({p.1,p.2} : Finset (Fin K)) ⊆ R then 1 else 0) *
          (if p.2 ≤ p.1 then 1 / ((C : ℝ) * ((p.1.val : ℝ) + 1)) else 0) := by
    calc
      ap C R = orderedPairAP C R := (orderedPairAP_eq_filtered C R).symm
      _ = _ := by simp only [orderedPairAP, Fintype.sum_prod_type]
  have hn (R : Finset (Fin K)) : nrrg C s R =
      ∑ u : Fin K, (if ({u} : Finset (Fin K)) ⊆ R then 1 else 0) *
        normalizedWeight C K s u := by
    rw [nrrg_eq_sum_normalizedWeight]
    simp only [Finset.singleton_subset_iff, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    simp
  simp only [ha, hn]
  exact maskMean_polynomial_product hm Finset.univ Finset.univ
    (fun p : Fin K × Fin K => ({p.1,p.2} : Finset (Fin K)))
    (fun u : Fin K => ({u} : Finset (Fin K)))
    (fun p => if p.2 ≤ p.1 then 1 / ((C : ℝ) * ((p.1.val : ℝ) + 1)) else 0)
    (normalizedWeight C K s)

def finiteCalibrationAPNRRGCrossMoment (C K : ℕ) (s : ℝ) : ℝ :=
  finiteCalibrationMean C K (fun R => ap C R * nrrg C s R)

theorem finiteCalibrationAPNRRGCrossMoment_exact {C K : ℕ}
    (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationAPNRRGCrossMoment C K s =
      (∑ m : Fin (C + 1), ∑ p : Fin K × Fin K, ∑ u : Fin K,
        ((m.val.choose (({p.1,p.2} : Finset (Fin K)) ∪ {u}).card : ℝ) /
          (K.choose (({p.1,p.2} : Finset (Fin K)) ∪ {u}).card : ℝ)) *
        ((if p.2 ≤ p.1 then 1 / ((C : ℝ) * ((p.1.val : ℝ) + 1)) else 0) *
          normalizedWeight C K s u)) / ((C : ℝ) + 1) := by
  unfold finiteCalibrationAPNRRGCrossMoment finiteCalibrationMean
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  exact conditional_ap_nrrg_cross_moment_exact (le_trans (by omega : m.val ≤ C) hCK) s

def finiteCalibrationCovariance (C K : ℕ) (f g : Finset (Fin K) → ℝ) : ℝ :=
  finiteCalibrationMean C K (fun R =>
    (f R - finiteCalibrationMean C K f) * (g R - finiteCalibrationMean C K g))

theorem finiteCalibrationCovariance_eq_cross_sub_means {C K : ℕ}
    (hCK : C ≤ K) (f g : Finset (Fin K) → ℝ) :
    finiteCalibrationCovariance C K f g =
      finiteCalibrationMean C K (fun R => f R * g R) -
        finiteCalibrationMean C K f * finiteCalibrationMean C K g := by
  unfold finiteCalibrationCovariance
  let a := finiteCalibrationMean C K f
  let b := finiteCalibrationMean C K g
  change finiteCalibrationMean C K (fun R => (f R - a) * (g R - b)) = _
  rw [show (fun R => (f R - a) * (g R - b)) =
    (fun R => ((f R * g R - f R * b) - g R * a) + a * b) by funext R; ring]
  rw [finiteCalibrationMean_add, finiteCalibrationMean_sub,
    finiteCalibrationMean_sub, finiteCalibrationMean_mul_const,
    finiteCalibrationMean_mul_const, finiteCalibrationMean_const hCK]
  change _ - a * b - b * a + a * b = _ - a * b
  ring

def finiteCalibrationAPNRRGCovariance (C K : ℕ) (s : ℝ) : ℝ :=
  finiteCalibrationCovariance C K (ap C) (nrrg C s)

theorem finiteCalibrationAPNRRGCovariance_exact {C K : ℕ}
    (hCK : C ≤ K) (s : ℝ) :
    finiteCalibrationAPNRRGCovariance C K s =
      finiteCalibrationAPNRRGCrossMoment C K s -
        finiteCalibrationAPMean C K * finiteCalibrationNRRGMean C K s := by
  exact finiteCalibrationCovariance_eq_cross_sub_means hCK (ap C) (nrrg C s)

end
end NRRGProportionalCutoff
