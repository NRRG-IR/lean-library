import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.BoundedMomentCriterion

/-! # Square-root Young parameter for asymptotic risk equivalence -/

namespace NRRGProportionalCutoff
noncomputable section

theorem ap_div_sqrt_eq_sqrt (a : ℝ) (ha : 0 < a) :
    a / Real.sqrt a = Real.sqrt a := by
  have hs : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ha)
  apply (div_eq_iff hs).2
  rw [← pow_two]
  exact (Real.sq_sqrt ha.le).symm

theorem ap_div_sqrt_tendsto_zero
    (A : ℕ → ℝ)
    (hpos : ∀ᶠ C in Filter.atTop, 0 < A C)
    (hA : Filter.Tendsto A Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun C => A C / Real.sqrt (A C))
      Filter.atTop (nhds 0) := by
  have hsqrt : Filter.Tendsto (fun C => Real.sqrt (A C))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hA
  have heq : (fun C => Real.sqrt (A C)) =ᶠ[Filter.atTop]
      (fun C => A C / Real.sqrt (A C)) := by
    filter_upwards [hpos] with C hC
    exact (ap_div_sqrt_eq_sqrt (A C) hC).symm
  exact Filter.Tendsto.congr' heq hsqrt

theorem risk_tendsto_of_sqrt_auxiliary
    (N A R : ℕ → ℝ) (L : ℝ)
    (hsandwich : ∀ᶠ C in Filter.atTop,
      (1 - Real.sqrt (A C)) * N C +
          (1 - 1 / Real.sqrt (A C)) * A C ≤ R C ∧
      R C ≤ (1 + Real.sqrt (A C)) * N C +
          (1 + 1 / Real.sqrt (A C)) * A C)
    (hN : Filter.Tendsto N Filter.atTop (nhds L))
    (hpos : ∀ᶠ C in Filter.atTop, 0 < A C)
    (hA : Filter.Tendsto A Filter.atTop (nhds 0)) :
    Filter.Tendsto R Filter.atTop (nhds L) := by
  have hsqrt : Filter.Tendsto (fun C => Real.sqrt (A C))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hA
  exact risk_tendsto_of_convergent_principal
    N A R (fun C => Real.sqrt (A C)) L
    hsandwich hN hsqrt (ap_div_sqrt_tendsto_zero A hpos hA) hA

end
end NRRGProportionalCutoff
