import NRRG.Calibration.Feasible.Core.Law

/-! Exact unconditional containment moments under the feasible calibration law. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

/-- Unconditional inclusion coefficient, with totalized division. -/
def feasibleInclusion (C K d : ℕ) : ℝ :=
  crossMomentAverageInclusion (feasibleHitCapacity C K) K d

/-- Binomial reduction of the averaged inclusion coefficient. -/
theorem feasibleInclusion_binomial (C K d : ℕ) :
    feasibleInclusion C K d =
      ((feasibleHitCapacity C K).choose d : ℝ) /
        (((d : ℝ) + 1) * (K.choose d : ℝ)) := by
  let M := feasibleHitCapacity C K
  have h := Nat.add_one_mul_choose_eq M d
  have hc : ((M : ℝ) + 1) * (M.choose d : ℝ) =
      ((M + 1).choose (d + 1) : ℝ) * ((d : ℝ) + 1) := by
    exact_mod_cast h
  change ((M + 1).choose (d + 1) : ℝ) /
      (((M : ℝ) + 1) * (K.choose d : ℝ)) =
    (M.choose d : ℝ) / (((d : ℝ) + 1) * (K.choose d : ℝ))
  by_cases hz : (K.choose d : ℝ) = 0
  · simp [hz]
  · have hM : (M : ℝ) + 1 ≠ 0 := by positivity
    have hd : (d : ℝ) + 1 ≠ 0 := by positivity
    apply (div_eq_div_iff (mul_ne_zero hM hz) (mul_ne_zero hd hz)).2
    linear_combination -(K.choose d : ℝ) * hc

/-- Exact probability of containment of an arbitrary fixed rank subset. -/
theorem feasibleCalibrationMean_contains {C K : ℕ} (S : Finset (Fin K)) :
    feasibleCalibrationMean C K (fun R => if S ⊆ R then 1 else 0) =
      feasibleInclusion C K S.card := by
  classical
  let M := feasibleHitCapacity C K
  have h (m : Fin (M + 1)) :
      maskMean K m.val (fun R => if S ⊆ R then 1 else 0) =
        crossMomentInclusion K m.val S.card :=
    maskMean_contains_choose (le_trans (by omega : m.val ≤ M)
      (feasibleHitCapacity_le_cutoff C K)) S
  change (∑ m : Fin (M + 1), maskMean K m.val
    (fun R => if S ⊆ R then 1 else 0)) / ((M : ℝ) + 1) =
      crossMomentAverageInclusion M K S.card
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => crossMomentInclusion K m S.card)]
  exact crossMoment_average_inclusion M K S.card

/-- Finite linearity over arbitrary index sets. -/
theorem feasibleCalibrationMean_sum (C K : ℕ) {ι : Type*}
    (I : Finset ι) (f : ι → Finset (Fin K) → ℝ) :
    feasibleCalibrationMean C K (fun R => ∑ i ∈ I, f i R) =
      ∑ i ∈ I, feasibleCalibrationMean C K (f i) := by
  unfold feasibleCalibrationMean finiteCalibrationMean
  simp_rw [maskMean_sum]
  rw [Finset.sum_comm, Finset.sum_div]

/-- Exact expectation of an arbitrary weighted containment polynomial. -/
theorem feasibleCalibrationMean_polynomial (C K : ℕ) {ι : Type*}
    (I : Finset ι) (A : ι → Finset (Fin K)) (w : ι → ℝ) :
    feasibleCalibrationMean C K (fun R =>
      ∑ i ∈ I, (if A i ⊆ R then 1 else 0) * w i) =
      ∑ i ∈ I, feasibleInclusion C K (A i).card * w i := by
  classical
  rw [feasibleCalibrationMean_sum]
  apply Finset.sum_congr rfl
  intro i _
  change finiteCalibrationMean (feasibleHitCapacity C K) K
    (fun R => (if A i ⊆ R then 1 else 0) * w i) = _
  rw [finiteCalibrationMean_mul_const]
  change feasibleCalibrationMean C K (fun R => if A i ⊆ R then 1 else 0) * w i = _
  rw [feasibleCalibrationMean_contains]

end
end NRRGProportionalCutoff
