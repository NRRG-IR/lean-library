import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.AsymptoticMinimizingSequences

/-! # Asymptotic Uniqueness -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Two trajectories agreeing with a common reference at logarithmic scale
also agree with one another at that scale. -/
theorem polynomial_logarithmic_agreement_sub
    (a b r : ℕ → ℝ)
    (ha : Tendsto (fun C : ℕ => (a C - r C) * Real.log (C : ℝ)) atTop (𝓝 0))
    (hb : Tendsto (fun C : ℕ => (b C - r C) * Real.log (C : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun C : ℕ => (a C - b C) * Real.log (C : ℝ)) atTop (𝓝 0) := by
  have h := ha.sub hb
  rw [sub_self] at h
  change Tendsto (fun C : ℕ => (a C - r C) * Real.log (C : ℝ) -
    (b C - r C) * Real.log (C : ℝ)) atTop (𝓝 0) at h
  have heq : (fun C : ℕ => (a C - r C) * Real.log (C : ℝ) -
      (b C - r C) * Real.log (C : ℝ)) =
      (fun C : ℕ => (a C - b C) * Real.log (C : ℝ)) := by
    funext C
    ring
  rw [heq] at h
  exact h

/-- Every pair of asymptotically minimizing trajectories agrees at logarithmic scale. -/
theorem polynomial_asymptotic_minimizers_logarithmic_agreement
    (p : ℝ) (hp : 1 < p) (a b : ℕ → ℝ)
    (ha : Tendsto (polynomialNormalizedExcessRisk p a) atTop (𝓝 0))
    (hb : Tendsto (polynomialNormalizedExcessRisk p b) atTop (𝓝 0)) :
    Tendsto (fun C : ℕ => (a C - b C) * Real.log (C : ℝ)) atTop (𝓝 0) :=
  polynomial_logarithmic_agreement_sub a b (principalRefinedTrajectory p)
    ((polynomial_normalized_excess_risk_refined_iff p hp a).1 ha)
    ((polynomial_normalized_excess_risk_refined_iff p hp b).1 hb)

/-- Relative to any asymptotic minimizer, logarithmic agreement characterizes
all other asymptotic minimizers. -/
theorem polynomial_asymptotic_minimizer_agreement_iff
    (p : ℝ) (hp : 1 < p) (a b : ℕ → ℝ)
    (ha : Tendsto (polynomialNormalizedExcessRisk p a) atTop (𝓝 0)) :
    Tendsto (polynomialNormalizedExcessRisk p b) atTop (𝓝 0) ↔
    Tendsto (fun C : ℕ => (a C - b C) * Real.log (C : ℝ)) atTop (𝓝 0) := by
  constructor
  · exact polynomial_asymptotic_minimizers_logarithmic_agreement p hp a b ha
  · intro hab
    apply (polynomial_normalized_excess_risk_refined_iff p hp b).2
    have h := ((polynomial_normalized_excess_risk_refined_iff p hp a).1 ha).sub hab
    rw [sub_self] at h
    change Tendsto (fun C : ℕ =>
      (a C - principalRefinedTrajectory p C) * Real.log (C : ℝ) -
      (a C - b C) * Real.log (C : ℝ)) atTop (𝓝 0) at h
    have heq : (fun C : ℕ =>
        (a C - principalRefinedTrajectory p C) * Real.log (C : ℝ) -
        (a C - b C) * Real.log (C : ℝ)) =
        (fun C : ℕ => (b C - principalRefinedTrajectory p C) * Real.log (C : ℝ)) := by
      funext C
      ring
    rw [heq] at h
    exact h

end
end NRRGProportionalCutoff
