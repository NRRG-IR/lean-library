import NRRG.Cutoff.PolynomialSuperlinear.Principal.OffDiagonal.VaryingAsymptotics

/-! # Perturbation Transfer -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Transfer a logarithmically scaled perturbation to an exponential limit.
The value at capacity zero is immaterial to the eventual equality. -/
theorem principal_logarithmic_perturbation_power_transfer
    (u : ℕ → ℝ) (t lam : ℝ)
    (hu : Tendsto (fun C : ℕ => u C * Real.log (C : ℝ)) atTop (𝓝 t)) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (lam * u C))
      atTop (𝓝 (Real.exp (lam * t))) := by
  have hc : Tendsto (fun _ : ℕ => lam) atTop (𝓝 lam) := tendsto_const_nhds
  have hm : Tendsto (fun C : ℕ => lam * (u C * Real.log (C : ℝ)))
      atTop (𝓝 (lam * t)) := by
    simpa only [Pi.mul_def] using hc.mul hu
  have he : Tendsto (fun C : ℕ => Real.exp (lam * (u C * Real.log (C : ℝ))))
      atTop (𝓝 (Real.exp (lam * t))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hm
  apply Filter.Tendsto.congr' _ he
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  have hpos : 0 < (C : ℝ) := by
    exact_mod_cast (show 0 < C by omega)
  rw [Real.rpow_def_of_pos hpos]
  congr 1
  ring

/-- The diagonal logarithmic perturbation factor. -/
theorem principal_diagonal_logarithmic_perturbation_factor
    (p : ℝ) (s : ℕ → ℝ) (t : ℝ)
    (ht : Tendsto (fun C : ℕ =>
      (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))
      atTop (𝓝 t)) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (2 * (s C - principalCanonicalEquilibriumExponent p)))
      atTop (𝓝 (Real.exp (2 * t))) :=
  principal_logarithmic_perturbation_power_transfer
    (fun C => s C - principalCanonicalEquilibriumExponent p) t 2 ht

/-- The opposing off-diagonal logarithmic perturbation factor. -/
theorem principal_offDiagonal_logarithmic_perturbation_factor
    (p : ℝ) (s : ℕ → ℝ) (t : ℝ)
    (ht : Tendsto (fun C : ℕ =>
      (s C - principalCanonicalEquilibriumExponent p) * Real.log (C : ℝ))
      atTop (𝓝 t)) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (-2 * (p - 1) * (s C -
        principalCanonicalEquilibriumExponent p)))
      atTop (𝓝 (Real.exp (-2 * (p - 1) * t))) :=
  principal_logarithmic_perturbation_power_transfer
    (fun C => s C - principalCanonicalEquilibriumExponent p) t (-2 * (p - 1)) ht

end
end NRRGProportionalCutoff
