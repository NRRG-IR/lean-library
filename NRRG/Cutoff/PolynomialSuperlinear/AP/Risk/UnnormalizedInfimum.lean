import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.VariationalStability

/-! # Unnormalized Infimum -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- The global infimum of the original, unnormalized finite MSE. -/
def polynomialFiniteMSEInfimum (p : ℝ) (C : ℕ) : ℝ :=
  sInf (Set.range (fun x : ℝ => finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) x))

theorem polynomial_finiteMSE_range_bddBelow (p : ℝ) (C : ℕ) :
    BddBelow (Set.range (fun x : ℝ => finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) x)) := by
  refine ⟨0, ?_⟩
  rintro y ⟨x, rfl⟩
  exact polynomial_finiteMSE_nonnegative C _ x

theorem polynomial_finiteMSE_infimum_nonneg (p : ℝ) (C : ℕ) :
    0 ≤ polynomialFiniteMSEInfimum p C := by
  unfold polynomialFiniteMSEInfimum
  apply le_csInf
  · exact ⟨_, ⟨(0 : ℝ), rfl⟩⟩
  · rintro y ⟨x, rfl⟩
    exact polynomial_finiteMSE_nonnegative C _ x

theorem polynomial_finiteMSE_infimum_le (p : ℝ) (C : ℕ) (x : ℝ) :
    polynomialFiniteMSEInfimum p C ≤ finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) x := by
  unfold polynomialFiniteMSEInfimum
  exact csInf_le (polynomial_finiteMSE_range_bddBelow p C) ⟨x, rfl⟩

/-- Positive normalization commutes with the global infimum. -/
theorem polynomial_normalized_infimum_eq_scaled (p : ℝ) (C : ℕ) (hC : 0 < C) :
    polynomialNormalizedRiskInfimum p C =
      (C : ℝ) ^ (p - 1 / p) * polynomialFiniteMSEInfimum p C := by
  let A : ℝ := (C : ℝ) ^ (p - 1 / p)
  have hA : 0 < A := Real.rpow_pos_of_pos (by exact_mod_cast hC) _
  change polynomialNormalizedRiskInfimum p C = A * polynomialFiniteMSEInfimum p C
  apply le_antisymm
  · have hlow : polynomialNormalizedRiskInfimum p C / A ≤ polynomialFiniteMSEInfimum p C := by
      unfold polynomialFiniteMSEInfimum
      apply le_csInf
      · exact ⟨_, ⟨(0 : ℝ), rfl⟩⟩
      · rintro y ⟨x, rfl⟩
        apply (div_le_iff₀ hA).2
        rw [mul_comm]
        exact polynomial_normalized_risk_infimum_le p C x
    have hh := (div_le_iff₀ hA).1 hlow
    simpa only [mul_comm (polynomialFiniteMSEInfimum p C) A] using hh
  · unfold polynomialNormalizedRiskInfimum
    apply le_csInf
    · exact ⟨_, ⟨(0 : ℝ), rfl⟩⟩
    · rintro y ⟨x, rfl⟩
      exact mul_le_mul_of_nonneg_left (polynomial_finiteMSE_infimum_le p C x) hA.le

/-- The scaled original infimum converges to the optimal coefficient. -/
theorem polynomial_finiteMSE_scaled_infimum_tendsto (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) * polynomialFiniteMSEInfimum p C)
      atTop (𝓝 (principalLogarithmicProfile p (principalLogarithmicEquilibrium p))) := by
  apply (polynomial_normalized_risk_infimum_tendsto p hp).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  exact polynomial_normalized_infimum_eq_scaled p C (by omega)

theorem polynomial_finiteMSE_scaled_infimum_explicit_tendsto (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) * polynomialFiniteMSEInfimum p C)
      atTop (𝓝 ((p / 3) * (3 * principalLogarithmicDiagonalCoefficient p / (p - 1)) ^
        ((p - 1) / p))) := by
  rw [← principal_logarithmic_equilibrium_minimum_coefficient p hp]
  exact polynomial_finiteMSE_scaled_infimum_tendsto p hp

/-- Ratio formulation of the leading-order asymptotic equivalent. -/
theorem polynomial_finiteMSE_infimum_asymptotic_ratio (p : ℝ) (hp : 1 < p) :
    Tendsto (fun C : ℕ => polynomialFiniteMSEInfimum p C /
      (principalLogarithmicProfile p (principalLogarithmicEquilibrium p) *
        (C : ℝ) ^ (-(p - 1 / p)))) atTop (𝓝 1) := by
  let L := principalLogarithmicProfile p (principalLogarithmicEquilibrium p)
  have hL : 0 < L := principal_logarithmic_profile_pos p _ hp
  have ht : Tendsto (fun C : ℕ => ((C : ℝ) ^ (p - 1 / p) *
      polynomialFiniteMSEInfimum p C) / L) atTop (𝓝 1) := by
    have hbase : Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
        polynomialFiniteMSEInfimum p C) atTop (𝓝 L) :=
      polynomial_finiteMSE_scaled_infimum_tendsto p hp
    have hh := hbase.div (tendsto_const_nhds (x := L)) (ne_of_gt hL)
    rw [div_self (ne_of_gt hL)] at hh
    exact hh
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have ha : 0 < (C : ℝ) ^ (p - 1 / p) := Real.rpow_pos_of_pos hc _
  change ((C : ℝ) ^ (p - 1 / p) * polynomialFiniteMSEInfimum p C) / L =
    polynomialFiniteMSEInfimum p C / (L * (C : ℝ) ^ (-(p - 1 / p)))
  rw [Real.rpow_neg hc.le]
  field_simp [ne_of_gt hL, ne_of_gt ha]

end
end NRRGProportionalCutoff
