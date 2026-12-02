import NRRG.Calibration.Feasible.Inclusion.Moments

/-! Exact first, second and mixed score moments under the feasible law.
The AP denominator remains C; the NRRG denominator D is independent
of the sampling capacity, permitting both normalization conventions. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

/-- Product of two containment polynomials under the feasible law. -/
theorem feasibleCalibrationMean_polynomial_product (C K : ℕ)
    {ι τ : Type*} (I : Finset ι) (J : Finset τ)
    (A : ι → Finset (Fin K)) (B : τ → Finset (Fin K))
    (w : ι → ℝ) (v : τ → ℝ) :
    feasibleCalibrationMean C K (fun R =>
      (∑ i ∈ I, (if A i ⊆ R then 1 else 0) * w i) *
      (∑ j ∈ J, (if B j ⊆ R then 1 else 0) * v j)) =
      ∑ i ∈ I, ∑ j ∈ J, feasibleInclusion C K (A i ∪ B j).card * (w i * v j) := by
  classical
  have hs (R : Finset (Fin K)) :
      (∑ i ∈ I, (if A i ⊆ R then 1 else 0) * w i) *
      (∑ j ∈ J, (if B j ⊆ R then 1 else 0) * v j) =
      ∑ i ∈ I, ∑ j ∈ J, (if A i ∪ B j ⊆ R then 1 else 0) * (w i * v j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_mul_mul_comm, containment_mul]
  rw [show (fun R : Finset (Fin K) =>
      (∑ i ∈ I, (if A i ⊆ R then 1 else 0) * w i) *
      (∑ j ∈ J, (if B j ⊆ R then 1 else 0) * v j)) = _ from funext hs]
  rw [feasibleCalibrationMean_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact feasibleCalibrationMean_polynomial C K J (fun j => A i ∪ B j) (fun j => w i * v j)

/-- AP coefficient for an ordered pair of ranks. -/
def feasibleAPWeight {K : ℕ} (C : ℕ) (p : Fin K × Fin K) : ℝ :=
  if p.2 ≤ p.1 then 1 / ((C : ℝ) * ((p.1.val : ℝ) + 1)) else 0

/-- Rank weight with independently specified denominator capacity. -/
def feasibleScoreWeight {K : ℕ} (D : ℕ) (s : ℝ) (r : Fin K) : ℝ :=
  rank r ^ (-s) / harmonic D s

theorem feasible_ap_polynomial {K : ℕ} (C : ℕ) (R : Finset (Fin K)) :
    ap C R = ∑ p : Fin K × Fin K,
      (if ({p.1,p.2} : Finset (Fin K)) ⊆ R then 1 else 0) * feasibleAPWeight C p := by
  calc
    ap C R = orderedPairAP C R := (orderedPairAP_eq_filtered C R).symm
    _ = _ := by simp only [orderedPairAP, Fintype.sum_prod_type, feasibleAPWeight]

theorem feasible_fullNRRG_polynomial {K : ℕ} (D : ℕ) (s : ℝ) (R : Finset (Fin K)) :
    fullCapacityNRRG D s R = ∑ r : Fin K,
      (if ({r} : Finset (Fin K)) ⊆ R then 1 else 0) * feasibleScoreWeight D s r := by
  classical
  unfold fullCapacityNRRG
  rw [Finset.sum_div]
  simp only [Finset.singleton_subset_iff, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  simp [feasibleScoreWeight]

theorem feasible_nrrg_eq_full {K : ℕ} (C : ℕ) (s : ℝ) (R : Finset (Fin K)) :
    nrrg C s R = fullCapacityNRRG (feasibleHitCapacity C K) s R := rfl

theorem feasible_ap_mean_exact (C K : ℕ) :
    feasibleCalibrationMean C K (ap C) = ∑ p : Fin K × Fin K,
      feasibleInclusion C K ({p.1,p.2} : Finset (Fin K)).card * feasibleAPWeight C p := by
  simp only [show (ap C : Finset (Fin K) → ℝ) = _ from funext (feasible_ap_polynomial C)]
  exact feasibleCalibrationMean_polynomial C K Finset.univ
    (fun p : Fin K × Fin K => ({p.1,p.2} : Finset (Fin K))) (feasibleAPWeight C)

theorem feasible_fullNRRG_mean_exact (C K D : ℕ) (s : ℝ) :
    feasibleCalibrationMean C K (fullCapacityNRRG D s) = ∑ r : Fin K,
      feasibleInclusion C K ({r} : Finset (Fin K)).card * feasibleScoreWeight D s r := by
  simp only [show (fullCapacityNRRG D s : Finset (Fin K) → ℝ) = _ from funext
      (feasible_fullNRRG_polynomial D s)]
  exact feasibleCalibrationMean_polynomial C K Finset.univ
    (fun r : Fin K => ({r} : Finset (Fin K))) (feasibleScoreWeight D s)

theorem feasible_ap_secondMoment_exact (C K : ℕ) :
    feasibleCalibrationMean C K (fun R => (ap C R)^2) =
      ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
        feasibleInclusion C K (({p.1,p.2} : Finset (Fin K)) ∪ {q.1,q.2}).card *
          (feasibleAPWeight C p * feasibleAPWeight C q) := by
  simp only [pow_two, feasible_ap_polynomial]
  exact feasibleCalibrationMean_polynomial_product C K Finset.univ Finset.univ
    (fun p : Fin K × Fin K => ({p.1,p.2} : Finset (Fin K)))
    (fun q : Fin K × Fin K => ({q.1,q.2} : Finset (Fin K)))
    (feasibleAPWeight C) (feasibleAPWeight C)

theorem feasible_fullNRRG_secondMoment_exact (C K D : ℕ) (s : ℝ) :
    feasibleCalibrationMean C K (fun R => (fullCapacityNRRG D s R)^2) =
      ∑ r : Fin K, ∑ t : Fin K,
        feasibleInclusion C K (({r} : Finset (Fin K)) ∪ {t}).card *
          (feasibleScoreWeight D s r * feasibleScoreWeight D s t) := by
  simp only [pow_two, feasible_fullNRRG_polynomial]
  exact feasibleCalibrationMean_polynomial_product C K Finset.univ Finset.univ
    (fun r : Fin K => ({r} : Finset (Fin K)))
    (fun t : Fin K => ({t} : Finset (Fin K)))
    (feasibleScoreWeight D s) (feasibleScoreWeight D s)

theorem feasible_ap_fullNRRG_crossMoment_exact (C K D : ℕ) (s : ℝ) :
    feasibleCalibrationMean C K (fun R => ap C R * fullCapacityNRRG D s R) =
      ∑ p : Fin K × Fin K, ∑ r : Fin K,
        feasibleInclusion C K (({p.1,p.2} : Finset (Fin K)) ∪ {r}).card *
          (feasibleAPWeight C p * feasibleScoreWeight D s r) := by
  simp only [feasible_ap_polynomial, feasible_fullNRRG_polynomial]
  exact feasibleCalibrationMean_polynomial_product C K Finset.univ Finset.univ
    (fun p : Fin K × Fin K => ({p.1,p.2} : Finset (Fin K)))
    (fun r : Fin K => ({r} : Finset (Fin K)))
    (feasibleAPWeight C) (feasibleScoreWeight D s)

end
end NRRGProportionalCutoff
