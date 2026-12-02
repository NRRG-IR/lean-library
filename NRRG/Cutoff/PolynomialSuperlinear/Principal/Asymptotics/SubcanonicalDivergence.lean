import NRRG.Cutoff.PolynomialSuperlinear.Principal.Asymptotics.PositiveLimitDivergence
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Core.PositiveDecomposition

/-! # Subcanonical Divergence -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- The canonical normalization strictly exceeds the subcanonical off-diagonal rate. -/
theorem principal_subcanonical_excess_normalization
    (p s : ℝ) (hp : 1 < p)
    (hs : s < principalCanonicalEquilibriumExponent p) :
    2 * s * (p - 1) < p - 1 / p := by
  have he := (principal_canonical_equilibrium_decay p hp).1
  have hm := mul_lt_mul_of_pos_right hs (show 0 < p - 1 by linarith)
  linarith

/-- The original normalized off-diagonal component diverges below equilibrium. -/
theorem principal_subcanonical_offDiagonal_divergence
    (p s : ℝ) (hp : 1 < p) (hs0 : 0 ≤ s)
    (hs : s < principalCanonicalEquilibriumExponent p) :
    Tendsto (polynomialPrincipalOffDiagonal p (fun _ => s)) atTop atTop := by
  have hs1 : s < 1 := hs.trans (principal_canonical_equilibrium_range p hp).2
  let f : ℕ → ℝ := fun C =>
    (harmonic (Nat.ceil ((C : ℝ) ^ p)) s / harmonic C s) ^ 2 *
      ((C : ℝ) * ((C : ℝ) - 1) /
        (3 * (Nat.ceil ((C : ℝ) ^ p) : ℝ) *
          ((Nat.ceil ((C : ℝ) ^ p) : ℝ) - 1)))
  have hf : Tendsto (fun C : ℕ => (C : ℝ) ^ (2 * s * (p - 1)) * f C)
      atTop (𝓝 (1 / 3)) := by
    simpa only [f] using principal_offDiagonal_subcritical_asymptotic p s hp hs0 hs1
  have hd := principal_positive_limit_power_divergence f
    (2 * s * (p - 1)) (p - 1 / p) (1 / 3)
    (principal_subcanonical_excess_normalization p s hp hs) (by norm_num) hf
  apply Filter.Tendsto.congr' _ hd
  filter_upwards with C
  let K : ℕ := Nat.ceil ((C : ℝ) ^ p)
  change (C : ℝ) ^ (p - 1 / p) *
      ((harmonic K s / harmonic C s) ^ 2 *
        ((C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1)))) =
    (C : ℝ) ^ (p - 1 / p) *
      (((C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))) *
        harmonic K s ^ 2) / harmonic C s ^ 2
  ring

/-- Every fixed nonnegative subcanonical exponent has divergent normalized moment. -/
theorem principal_subcanonical_moment_divergence
    (p s : ℝ) (hp : 1 < p) (hs0 : 0 ≤ s)
    (hs : s < principalCanonicalEquilibriumExponent p) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p (fun _ => s)) atTop atTop := by
  apply principal_divergence_of_eventually_le
    (polynomialPrincipalOffDiagonal p (fun _ => s)) _
    (principal_subcanonical_offDiagonal_divergence p s hp hs0 hs)
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with C hC
  exact (polynomialPrincipal_components_le_moment p hp (fun _ => s) C hC).2

end
end NRRGProportionalCutoff
