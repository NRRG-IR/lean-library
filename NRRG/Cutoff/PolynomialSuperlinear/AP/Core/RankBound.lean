import NRRG.Cutoff.PolynomialSuperlinear.AP.Core.ExactMoment

/-!
# Pointwise AP rank bound

A finite-sample bound useful when estimating the AP second moment.
This is not yet the polynomial-cutoff little-o theorem.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- AP is bounded by the hit count times the harmonic mass of its hit ranks,
normalized by relevance capacity. -/
theorem ap_le_hitcount_harmonic {C K : ℕ} (hC : 0 < C)
    (R : Finset (Fin K)) :
    ap C R ≤
      ((R.card : ℝ) / C) * (∑ r ∈ R, 1 / rank r) := by
  have hr (r : Fin K) : 0 ≤ rank r := by
    unfold rank
    positivity
  have hsum :
      (∑ r ∈ R, ((R.filter (fun i => i ≤ r)).card : ℝ) / rank r) ≤
      ∑ r ∈ R, (R.card : ℝ) / rank r := by
    apply Finset.sum_le_sum
    intro r hrR
    have hc : (R.filter (fun i => i ≤ r)).card ≤ R.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (hr r)
  unfold ap
  have hC' : (0 : ℝ) ≤ C := by positivity
  have hdiv := div_le_div_of_nonneg_right hsum hC'
  have hrewrite :
      (∑ r ∈ R, (R.card : ℝ) / rank r) / (C : ℝ) =
      ((R.card : ℝ) / C) * (∑ r ∈ R, 1 / rank r) := by
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hrR
    ring
  rw [hrewrite] at hdiv
  exact hdiv

end
end NRRGProportionalCutoff
