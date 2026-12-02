import NRRG.Cutoff.PolynomialSuperlinear.Principal.OffDiagonal.CriticalSupercriticalAsymptotics
import NRRG.Cutoff.PolynomialSuperlinear.Principal.Asymptotics.ComponentLimitTransfer

/-! # Canonical Equilibrium Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Fixed-exponent balance of the two principal polynomial decay rates. -/
def principalCanonicalEquilibriumExponent (p : ℝ) : ℝ := (p + 1) / (2 * p)

theorem principal_canonical_equilibrium_range (p : ℝ) (hp : 1 < p) :
    1 / 2 < principalCanonicalEquilibriumExponent p ∧
      principalCanonicalEquilibriumExponent p < 1 := by
  unfold principalCanonicalEquilibriumExponent
  have h : 0 < 2 * p := by linarith
  constructor
  · apply (lt_div_iff₀ h).2
    linarith
  · apply (div_lt_iff₀ h).2
    linarith

theorem principal_canonical_equilibrium_decay (p : ℝ) (hp : 1 < p) :
    2 * principalCanonicalEquilibriumExponent p * (p - 1) = p - 1 / p ∧
      p + 1 - 2 * principalCanonicalEquilibriumExponent p = p - 1 / p := by
  have hn : p ≠ 0 := by linarith
  unfold principalCanonicalEquilibriumExponent
  constructor <;> field_simp [hn] <;> ring

theorem principal_canonical_equilibrium_coefficient (p : ℝ) (hp : 1 < p) :
    (1 - principalCanonicalEquilibriumExponent p) ^ 2 *
      realZeta (2 * principalCanonicalEquilibriumExponent p) / 2 =
      (p - 1) ^ 2 / (8 * p ^ 2) * realZeta (1 + 1 / p) := by
  have hn : p ≠ 0 := by linarith
  have hz : 2 * principalCanonicalEquilibriumExponent p = 1 + 1 / p := by
    unfold principalCanonicalEquilibriumExponent
    field_simp [hn]
  rw [hz]
  unfold principalCanonicalEquilibriumExponent
  generalize realZeta (1 + 1 / p) = z
  field_simp [hn]; ring

/-- The canonical diagonal limit in the original scaled component definition. -/
theorem principal_canonical_equilibrium_diagonal (p : ℝ) (hp : 1 < p) :
    Tendsto (polynomialPrincipalDiagonal p (fun _ => principalCanonicalEquilibriumExponent p))
      atTop (𝓝 ((p - 1) ^ 2 / (8 * p ^ 2) * realZeta (1 + 1 / p))) := by
  have hr := principal_canonical_equilibrium_range p hp
  have he := principal_canonical_equilibrium_decay p hp
  have hd := principal_diagonal_intermediate_asymptotic p
    (principalCanonicalEquilibriumExponent p) hp hr.1 hr.2
  rw [he.2, principal_canonical_equilibrium_coefficient p hp] at hd
  apply Filter.Tendsto.congr' _ hd
  filter_upwards with C
  let K : ℕ := Nat.ceil ((C : ℝ) ^ p)
  let s : ℝ := principalCanonicalEquilibriumExponent p
  change (C : ℝ) ^ (p - 1 / p) *
      (((C : ℝ) / (2 * (K : ℝ)) -
        (C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))) *
        (harmonic K (2 * s) / harmonic C s ^ 2)) =
    (C : ℝ) ^ (p - 1 / p) *
      (((C : ℝ) / (2 * (K : ℝ)) -
        (C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))) *
        harmonic K (2 * s)) / harmonic C s ^ 2
  ring

/-- The canonical off-diagonal limit in the original scaled component definition. -/
theorem principal_canonical_equilibrium_offDiagonal (p : ℝ) (hp : 1 < p) :
    Tendsto (polynomialPrincipalOffDiagonal p (fun _ => principalCanonicalEquilibriumExponent p))
      atTop (𝓝 (1 / 3)) := by
  have hr := principal_canonical_equilibrium_range p hp
  have he := principal_canonical_equilibrium_decay p hp
  have ho := principal_offDiagonal_subcritical_asymptotic p
    (principalCanonicalEquilibriumExponent p) hp (by linarith [hr.1]) hr.2
  rw [he.1] at ho
  apply Filter.Tendsto.congr' _ ho
  filter_upwards with C
  let K : ℕ := Nat.ceil ((C : ℝ) ^ p)
  let s : ℝ := principalCanonicalEquilibriumExponent p
  change (C : ℝ) ^ (p - 1 / p) *
      ((harmonic K s / harmonic C s) ^ 2 *
        ((C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1)))) =
    (C : ℝ) ^ (p - 1 / p) *
      (((C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))) *
        harmonic K s ^ 2) / harmonic C s ^ 2
  ring

/-- Exact limit of the original scaled benchmark moment at the fixed balance exponent. -/
theorem principal_canonical_equilibrium_asymptotic (p : ℝ) (hp : 1 < p) :
    Tendsto (polynomialBenchmarkNRRGSecondMoment p
      (fun _ => principalCanonicalEquilibriumExponent p)) atTop
      (𝓝 (1 / 3 + (p - 1) ^ 2 / (8 * p ^ 2) * realZeta (1 + 1 / p))) := by
  simpa only [add_comm] using
    polynomialPrincipal_moment_tendsto_of_components p hp
      (fun _ => principalCanonicalEquilibriumExponent p) _ _
      (principal_canonical_equilibrium_diagonal p hp)
      (principal_canonical_equilibrium_offDiagonal p hp)

end
end NRRGProportionalCutoff
