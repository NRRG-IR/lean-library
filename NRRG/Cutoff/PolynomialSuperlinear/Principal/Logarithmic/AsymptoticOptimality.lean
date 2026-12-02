import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.CenteredStability

/-! # Asymptotic Optimality -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- A profile value approaching its minimum forces its argument to approach the minimizer. -/
theorem principal_logarithmic_profile_minimum_stability
    (p : ℝ) (hp : 1 < p) (t : ℕ → ℝ)
    (ht : Tendsto (fun C => principalLogarithmicProfile p (t C)) atTop
      (𝓝 (principalLogarithmicProfile p (principalLogarithmicEquilibrium p)))) :
    Tendsto t atTop (𝓝 (principalLogarithmicEquilibrium p)) := by
  let q := principalLogarithmicEquilibrium p
  let L := principalLogarithmicProfile p q
  let k := principalLogarithmicStabilityConstant p
  have hL : 0 < L := principal_logarithmic_profile_pos p q hp
  have hk : 0 < k := principal_logarithmic_stability_constant_pos p hp
  have hc : Tendsto (fun _ : ℕ => L) atTop (𝓝 L) := tendsto_const_nhds
  have hr : Tendsto (fun C => principalLogarithmicProfile p (t C) / L)
      atTop (𝓝 1) := by
    have htL : Tendsto (fun C => principalLogarithmicProfile p (t C))
        atTop (𝓝 L) := ht
    have hd := htL.div hc (ne_of_gt hL)
    simpa only [Pi.div_def, div_self (ne_of_gt hL)] using hd
  apply Metric.tendsto_nhds.2
  intro e he
  have he' : 0 < k * e ^ 2 := mul_pos hk (pow_pos he 2)
  filter_upwards [Metric.tendsto_nhds.1 hr (k * e ^ 2) he'] with C hC
  have hb := principal_logarithmic_centered_stability p (t C - q) hp
  change 1 + k * (t C - q) ^ 2 ≤ principalLogarithmicProfile p (q + (t C - q)) / L at hb
  rw [show q + (t C - q) = t C by ring] at hb
  rw [Real.dist_eq, abs_lt] at hC
  have hsq : (t C - q) ^ 2 < e ^ 2 := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left hn hk.le
    linarith only [hb, hC.2, hm]
  change dist (t C) q < e
  rw [Real.dist_eq, abs_lt]
  constructor
  · by_contra! hn
    have hh := mul_nonneg (show 0 ≤ -(t C - q) - e by linarith)
      (show 0 ≤ -(t C - q) + e by linarith)
    nlinarith only [hh, hsq]
  · by_contra! hn
    have hh := mul_nonneg (show 0 ≤ t C - q - e by linarith)
      (show 0 ≤ t C - q + e by linarith)
    nlinarith only [hh, hsq]

/-- Transfer convergence of the normalized moment to convergence of its moving profile. -/
theorem principal_logarithmic_profile_tendsto_of_moment
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p)))
    (L : ℝ)
    (hF : Tendsto (polynomialBenchmarkNRRGSecondMoment p s) atTop (𝓝 L)) :
    Tendsto (fun C : ℕ => principalLogarithmicProfile p
      ((s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ)))
      atTop (𝓝 L) := by
  let P : ℕ → ℝ := fun C => principalLogarithmicProfile p
    ((s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))
  let F := polynomialBenchmarkNRRGSecondMoment p s
  have hr : Tendsto (fun C => F C / P C) atTop (𝓝 1) :=
    principal_logarithmic_relative_profile_asymptotic p hp s hs
  have hd : Tendsto (fun C => F C / (F C / P C)) atTop (𝓝 L) := by
    simpa only [Pi.div_def, div_one] using hF.div hr (one_ne_zero : (1 : ℝ) ≠ 0)
  apply Filter.Tendsto.congr' _ hd
  filter_upwards [Metric.tendsto_nhds.1 hr (1 / 2) (by norm_num)] with C hC
  have hP : 0 < P C := principal_logarithmic_profile_pos p _ hp
  have hR : F C / P C ≠ 0 := by
    intro hz
    rw [hz, Real.dist_eq] at hC
    norm_num at hC
  have hFn : F C ≠ 0 := by
    intro hz
    apply hR
    rw [hz, zero_div]
  change F C / (F C / P C) = P C
  field_simp [hFn, ne_of_gt hP]

/-- Necessary and sufficient asymptotic logarithmic optimality in the canonical regime. -/
theorem principal_logarithmic_asymptotic_optimality_iff
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 (principalCanonicalEquilibriumExponent p))) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p s) atTop
      (𝓝 (principalLogarithmicProfile p (principalLogarithmicEquilibrium p))) ↔
    Tendsto (fun C : ℕ => (s C - principalCanonicalEquilibriumExponent p) *
      Real.log (C : ℝ)) atTop (𝓝 (principalLogarithmicEquilibrium p)) := by
  constructor
  · intro hF
    exact principal_logarithmic_profile_minimum_stability p hp _
      (principal_logarithmic_profile_tendsto_of_moment p hp s hs _ hF)
  · intro ht
    exact principal_logarithmic_profile_intrinsic_asymptotic p hp s _ ht

end
end NRRGProportionalCutoff
