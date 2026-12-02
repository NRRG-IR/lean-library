import NRRG.Cutoff.PolynomialSuperlinear.Principal.Logarithmic.RefinedTrajectory

/-! # Intrinsic Profile -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Finite logarithmic displacement implies convergence of the underlying sequence. -/
theorem principal_tendsto_of_logarithmic_displacement
    (s : ℕ → ℝ) (a t : ℝ)
    (ht : Tendsto (fun C : ℕ => (s C - a) * Real.log (C : ℝ))
      atTop (𝓝 t)) :
    Tendsto s atTop (𝓝 a) := by
  have hl : Tendsto (fun C : ℕ => Real.log (C : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun C : ℕ => (Real.log (C : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hl
  have hz : Tendsto (fun C : ℕ => (s C - a) * Real.log (C : ℝ) *
      (Real.log (C : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [Pi.mul_def, mul_zero] using ht.mul hi
  have hd : Tendsto (fun C : ℕ => s C - a) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' _ hz
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with C hC
    have hC' : 1 < (C : ℝ) := by
      exact_mod_cast (show 1 < C by omega)
    have hn := ne_of_gt (Real.log_pos hC')
    rw [mul_assoc, mul_inv_cancel₀ hn, mul_one]
  have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have hm : Tendsto (fun C : ℕ => s C - a + a) atTop (𝓝 a) := by
    simpa only [Pi.add_def, zero_add] using hd.add ha
  simpa only [sub_add_cancel] using hm

/-- The complete logarithmic profile requires only finite scaled displacement. -/
theorem principal_logarithmic_profile_intrinsic_asymptotic
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (t : ℝ)
    (ht : Tendsto (fun C : ℕ =>
      (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))
      atTop (𝓝 t)) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p s) atTop
      (𝓝 (principalLogarithmicProfile p t)) :=
  principal_logarithmic_profile_asymptotic p hp s t
    (principal_tendsto_of_logarithmic_displacement s
      (principalCanonicalEquilibriumExponent p) t ht) ht

end
end NRRGProportionalCutoff
