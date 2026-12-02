import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.UnnormalizedInfimum

/-! # Degree Limits -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Optimal polynomial decay degree. -/
def polynomialOptimalDecayDegree (p : ℝ) : ℝ := p - 1 / p

theorem principal_canonical_equilibrium_reciprocal (p : ℝ) (hp : p ≠ 0) :
    principalCanonicalEquilibriumExponent p = 1 / 2 + (1 / 2) * p⁻¹ := by
  unfold principalCanonicalEquilibriumExponent
  field_simp [hp]

theorem principal_canonical_equilibrium_degree_atTop :
    Tendsto principalCanonicalEquilibriumExponent atTop (𝓝 (1 / 2 : ℝ)) := by
  have hi : Tendsto (fun p : ℝ => p⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
    ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hi)
  rw [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  exact (principal_canonical_equilibrium_reciprocal p (by linarith)).symm

theorem principal_canonical_equilibrium_degree_atOne :
    Tendsto principalCanonicalEquilibriumExponent (𝓝 (1 : ℝ)) (𝓝 1) := by
  have h : ContinuousAt principalCanonicalEquilibriumExponent (1 : ℝ) := by
    unfold principalCanonicalEquilibriumExponent
    fun_prop (disch := norm_num)
  have he : principalCanonicalEquilibriumExponent 1 = 1 := by
    norm_num [principalCanonicalEquilibriumExponent]
  change Tendsto principalCanonicalEquilibriumExponent (𝓝 (1 : ℝ))
    (𝓝 (principalCanonicalEquilibriumExponent 1)) at h
  rw [he] at h
  exact h

theorem principal_canonical_equilibrium_degree_atOne_right :
    Tendsto principalCanonicalEquilibriumExponent (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝 1) :=
  principal_canonical_equilibrium_degree_atOne.mono_left nhdsWithin_le_nhds

theorem polynomial_optimal_decay_degree_atOne :
    Tendsto polynomialOptimalDecayDegree (𝓝 (1 : ℝ)) (𝓝 0) := by
  have h : ContinuousAt polynomialOptimalDecayDegree (1 : ℝ) := by
    unfold polynomialOptimalDecayDegree
    fun_prop (disch := norm_num)
  have he : polynomialOptimalDecayDegree 1 = 0 := by norm_num [polynomialOptimalDecayDegree]
  change Tendsto polynomialOptimalDecayDegree (𝓝 (1 : ℝ))
    (𝓝 (polynomialOptimalDecayDegree 1)) at h
  rw [he] at h
  exact h

theorem polynomial_optimal_decay_degree_atOne_right :
    Tendsto polynomialOptimalDecayDegree (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝 0) :=
  polynomial_optimal_decay_degree_atOne.mono_left nhdsWithin_le_nhds

theorem polynomial_optimal_decay_degree_atTop :
    Tendsto polynomialOptimalDecayDegree atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max 1 (b + 1))] with p hp
  have hp1 : 1 ≤ p := le_trans (le_max_left _ _) hp
  have hpb : b + 1 ≤ p := le_trans (le_max_right _ _) hp
  have hi : 1 / p ≤ 1 := (div_le_iff₀ (by linarith : 0 < p)).2 (by linarith)
  unfold polynomialOptimalDecayDegree
  linarith

theorem principal_canonical_equilibrium_degree_strictAnti :
    StrictAntiOn principalCanonicalEquilibriumExponent (Set.Ioi (1 : ℝ)) := by
  intro p hp q hq hpq
  change 1 < p at hp
  change 1 < q at hq
  unfold principalCanonicalEquilibriumExponent
  apply (div_lt_div_iff₀ (by linarith : 0 < 2 * q) (by linarith : 0 < 2 * p)).2
  nlinarith

theorem polynomial_optimal_decay_degree_strictMono :
    StrictMonoOn polynomialOptimalDecayDegree (Set.Ioi (1 : ℝ)) := by
  intro p hp q hq hpq
  change 1 < p at hp
  change 1 < q at hq
  have hi : 1 / q < 1 / p :=
    (div_lt_div_iff₀ (by linarith : 0 < q) (by linarith : 0 < p)).2 (by linarith)
  unfold polynomialOptimalDecayDegree
  linarith

theorem principal_canonical_equilibrium_degree_inverse (p : ℝ) (hp : 1 < p) :
    1 / (2 * principalCanonicalEquilibriumExponent p - 1) = p := by
  have hp0 : p ≠ 0 := by linarith
  have he : 2 * principalCanonicalEquilibriumExponent p - 1 = 1 / p := by
    unfold principalCanonicalEquilibriumExponent
    field_simp [hp0]; ring
  rw [he]
  field_simp [hp0]

theorem principal_canonical_equilibrium_degree_surjective (s : ℝ)
    (hs : 1 / 2 < s) (hs' : s < 1) :
    ∃ p : ℝ, 1 < p ∧ principalCanonicalEquilibriumExponent p = s := by
  have hd : 0 < 2 * s - 1 := by linarith
  refine ⟨1 / (2 * s - 1), ?_, ?_⟩
  · apply (lt_div_iff₀ hd).2
    linarith
  · unfold principalCanonicalEquilibriumExponent
    field_simp [ne_of_gt hd]; ring

theorem principal_canonical_equilibrium_degree_bijOn :
    Set.BijOn principalCanonicalEquilibriumExponent (Set.Ioi (1 : ℝ))
      (Set.Ioo (1 / 2 : ℝ) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact principal_canonical_equilibrium_range p hp
  · intro p hp q hq he
    have h1 := principal_canonical_equilibrium_degree_inverse p hp
    have h2 := principal_canonical_equilibrium_degree_inverse q hq
    rw [he] at h1
    exact h1.symm.trans h2
  · intro s hs
    obtain ⟨p, hp, he⟩ := principal_canonical_equilibrium_degree_surjective s hs.1 hs.2
    exact ⟨p, hp, he⟩

end
end NRRGProportionalCutoff
