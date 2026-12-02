import NRRG.Cutoff.PolynomialSuperlinear.Principal.Equilibrium.CanonicalEquilibriumAsymptotics

/-! # Canonical Decay Uniqueness -/

namespace NRRGProportionalCutoff
noncomputable section

/-- Polynomial decay exponent of the diagonal component. -/
def principalDiagonalDecayExponent (p s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then 1 + 2 * s * (p - 1)
  else if s < 1 then p + 1 - 2 * s else p - 1

/-- Polynomial decay exponent of the off-diagonal component. -/
def principalOffDiagonalDecayExponent (p s : ℝ) : ℝ :=
  2 * (p - 1) * min s 1

/-- Effective polynomial decay exponent, defined independently of the optimizer. -/
def principalEffectiveDecayExponent (p s : ℝ) : ℝ :=
  min (principalDiagonalDecayExponent p s) (principalOffDiagonalDecayExponent p s)

theorem principal_offDiagonal_decay_below_one (p s : ℝ) (hs : s ≤ 1) :
    principalOffDiagonalDecayExponent p s = 2 * s * (p - 1) := by
  unfold principalOffDiagonalDecayExponent
  rw [min_eq_left hs]
  ring

theorem principal_diagonal_decay_intermediate (p s : ℝ)
    (hs : 1 / 2 < s) (hs1 : s < 1) :
    principalDiagonalDecayExponent p s = p + 1 - 2 * s := by
  unfold principalDiagonalDecayExponent
  rw [ite_eq_right (not_le.mpr hs), ite_eq_left hs1]

theorem principal_diagonal_decay_above_one (p s : ℝ) (hs : 1 ≤ s) :
    principalDiagonalDecayExponent p s = p - 1 := by
  have h : ¬ s ≤ 1 / 2 := by linarith
  unfold principalDiagonalDecayExponent
  rw [ite_eq_right h, ite_eq_right (not_lt.mpr hs)]

theorem principal_effective_decay_at_equilibrium (p : ℝ) (hp : 1 < p) :
    principalEffectiveDecayExponent p (principalCanonicalEquilibriumExponent p) =
      p - 1 / p := by
  obtain ⟨hl, hu⟩ := principal_canonical_equilibrium_range p hp
  obtain ⟨ho, hd⟩ := principal_canonical_equilibrium_decay p hp
  unfold principalEffectiveDecayExponent
  rw [principal_diagonal_decay_intermediate p _ hl hu,
    principal_offDiagonal_decay_below_one p _ hu.le, ho, hd, min_self]

/-- Strict loss of polynomial decay at every noncanonical fixed exponent.
The algebraic inequality even holds for negative s; the moment interpretation
is restricted to the previously established nonnegative regimes. -/
theorem principal_effective_decay_strict_of_ne (p s : ℝ) (hp : 1 < p)
    (hne : s ≠ principalCanonicalEquilibriumExponent p) :
    principalEffectiveDecayExponent p s < p - 1 / p := by
  obtain ⟨hl, hu⟩ := principal_canonical_equilibrium_range p hp
  obtain ⟨ho, hd⟩ := principal_canonical_equilibrium_decay p hp
  unfold principalEffectiveDecayExponent
  rcases lt_or_gt_of_ne hne with hs | hs
  · apply lt_of_le_of_lt (min_le_right _ _)
    rw [principal_offDiagonal_decay_below_one p s (hs.trans hu).le, ← ho]
    have hm := mul_lt_mul_of_pos_right hs (show 0 < p - 1 by linarith)
    linarith
  · apply lt_of_le_of_lt (min_le_left _ _)
    by_cases hs1 : s < 1
    · rw [principal_diagonal_decay_intermediate p s (hl.trans hs) hs1, ← hd]
      linarith
    · rw [principal_diagonal_decay_above_one p s (le_of_not_gt hs1)]
      have hpos : 0 < p := by linarith
      have hrec : 1 / p < 1 := (div_lt_iff₀ hpos).2 (by simpa using hp)
      linarith

theorem principal_effective_decay_global_bound (p s : ℝ) (hp : 1 < p) :
    principalEffectiveDecayExponent p s ≤ p - 1 / p := by
  by_cases h : s = principalCanonicalEquilibriumExponent p
  · rw [h, principal_effective_decay_at_equilibrium p hp]
  · exact (principal_effective_decay_strict_of_ne p s hp h).le

theorem principal_effective_decay_eq_iff (p s : ℝ) (hp : 1 < p) :
    principalEffectiveDecayExponent p s = p - 1 / p ↔
      s = principalCanonicalEquilibriumExponent p := by
  constructor
  · intro he
    by_contra hn
    exact (ne_of_lt (principal_effective_decay_strict_of_ne p s hp hn)) he
  · intro he
    rw [he, principal_effective_decay_at_equilibrium p hp]

end
end NRRGProportionalCutoff
