import NRRG.Calibration.Finite.APVariance

/-! A quantitative positive lower bound for AP variance, obtained by
retaining the empty configuration and the singleton at rank one. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

private theorem two_configuration_bound (c k a : ℝ)
    (hc : 0 < c) (hk : 0 < k) :
    1 / (c^2 * (k + 1)) ≤ a^2 + (1/c - a)^2 / k := by
  have hk1 : 0 < k + 1 := by positivity
  have h : 0 ≤ ((k + 1) * c * a - 1)^2 := sq_nonneg _
  apply sub_nonneg.mp
  have he : a^2 + (1/c - a)^2 / k - 1 / (c^2 * (k + 1)) =
      ((k + 1) * c * a - 1)^2 / (c^2 * k * (k + 1)) := by
    field_simp [ne_of_gt hc, ne_of_gt hk, ne_of_gt hk1]; ring
  rw [he]
  exact div_nonneg h (by positivity)

/-- Retain two hit-count strata and one configuration in each. -/
theorem finiteCalibrationAPVariance_lower_bound {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) :
    1 / ((C : ℝ)^2 * ((C : ℝ)+1) * ((K : ℝ)+1)) ≤
      finiteCalibrationAPVariance C K := by
  have hK : 0 < K := lt_of_lt_of_le hC hCK
  let r : Fin K := ⟨0, hK⟩
  let i : Fin (C+1) := ⟨0, by omega⟩
  let j : Fin (C+1) := ⟨1, by omega⟩
  let a : ℝ := finiteCalibrationMean C K (ap C)
  let f : Finset (Fin K) → ℝ := fun R => (ap C R - a)^2
  have hf (R : Finset (Fin K)) : 0 ≤ f R := sq_nonneg _
  have hnon (m : Fin (C+1)) : 0 ≤ maskMean K m.val f := by
    unfold maskMean
    exact div_nonneg (Finset.sum_nonneg (fun R _ => hf R)) (by positivity)
  have he : (∅ : Finset (Fin K)) ∈ masks K 0 := by simp [masks]
  have hs : ({r} : Finset (Fin K)) ∈ masks K 1 := by simp [masks]
  have h0 : a^2 ≤ maskMean K i.val f := by
    change a^2 ≤ maskMean K 0 f
    unfold maskMean
    simp only [Nat.choose_zero_right, Nat.cast_one, div_one]
    calc
      a^2 = f ∅ := by simp [f, ap]
      _ ≤ _ := Finset.single_le_sum (fun R _ => hf R) he
  have h1 : (1/(C : ℝ)-a)^2 / (K : ℝ) ≤ maskMean K j.val f := by
    change _ ≤ maskMean K 1 f
    unfold maskMean
    simp only [Nat.choose_one_right]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      (1/(C : ℝ)-a)^2 = f {r} := by
        have hfilter : ({r} : Finset (Fin K)).filter (fun t => t ≤ r) = {r} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · exact fun h => h.1
          · intro ht
            subst t
            exact ⟨rfl, le_rfl⟩
        change (1/(C : ℝ)-a)^2 = (ap C ({r} : Finset (Fin K)) - a)^2
        unfold ap
        rw [Finset.sum_singleton, hfilter]
        simp [rank, r]
      _ ≤ _ := Finset.single_le_sum (fun R _ => hf R) hs
  have hij : i ≠ j := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = 1 at hh
    omega
  have hsum : maskMean K i.val f + maskMean K j.val f ≤
      ∑ m : Fin (C+1), maskMean K m.val f := by
    calc
      _ = ∑ m ∈ ({i,j} : Finset (Fin (C+1))), maskMean K m.val f := by simp [hij]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun m _ _ => hnon m)
  have hb := two_configuration_bound (C : ℝ) (K : ℝ) a (by exact_mod_cast hC) (by exact_mod_cast hK)
  change _ ≤ (∑ m : Fin (C+1), maskMean K m.val f) / ((C : ℝ)+1)
  calc
    _ = (1 / ((C : ℝ)^2 * ((K : ℝ)+1))) / ((C : ℝ)+1)  := by
      rw [div_div]
      congr 1; ring
    _ ≤ _ := div_le_div_of_nonneg_right (hb.trans ((add_le_add h0 h1).trans hsum)) (by positivity)

/-- AP variance is strictly positive throughout the feasible positive-capacity domain. -/
theorem finiteCalibrationAPVariance_pos {C K : ℕ}
    (hC : 0 < C) (hCK : C ≤ K) : 0 < finiteCalibrationAPVariance C K := by
  have hc : 0 < (C : ℝ) := by exact_mod_cast hC
  exact lt_of_lt_of_le (by positivity : 0 < 1 / ((C : ℝ)^2 * ((C : ℝ)+1) * ((K : ℝ)+1)))
    (finiteCalibrationAPVariance_lower_bound hC hCK)

end
end NRRGProportionalCutoff
