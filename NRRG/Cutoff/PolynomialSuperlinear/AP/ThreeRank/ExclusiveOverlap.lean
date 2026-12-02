import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.UniqueOverlap

/-!
# Exclusive coordinate orientations for three-rank off-diagonal interactions

The four possible coordinate identifications are exhaustive and pairwise
exclusive.  This is the finite combinatorial partition needed before
reindexing the off-diagonal AP interaction sum by its unique shared rank.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- The shared-coordinate relation has exactly one of its four orientations.
    The second conjunct expresses exclusivity directly: any two true
    coordinate identifications must be the same proposition index. -/
theorem apThreeRank_offdiagonal_exactly_one_orientation {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) ∧
    ¬ (p.1 = q.1 ∧ p.1 = q.2) ∧
    ¬ (p.1 = q.1 ∧ p.2 = q.1) ∧
    ¬ (p.1 = q.1 ∧ p.2 = q.2) ∧
    ¬ (p.1 = q.2 ∧ p.2 = q.1) ∧
    ¬ (p.1 = q.2 ∧ p.2 = q.2) ∧
    ¬ (p.2 = q.1 ∧ p.2 = q.2) := by
  have hex := apThreeRank_offdiagonal_share_coordinate p q h3 hp hq
  obtain ⟨r, hr, hunique⟩ :=
    apThreeRank_offdiagonal_unique_common_rank p q h3 hp hq
  have hpair : ∀ a b : Fin K,
      (a ∈ ({p.1, p.2} : Finset (Fin K)) ∧
       a ∈ ({q.1, q.2} : Finset (Fin K))) →
      (b ∈ ({p.1, p.2} : Finset (Fin K)) ∧
       b ∈ ({q.1, q.2} : Finset (Fin K))) → a = b := by
    intro a b ha hb
    calc
      a = r := hunique a ha
      _ = b := (hunique b hb).symm
  have hcross₁ : ¬ (p.1 = q.1 ∧ p.2 = q.2) := by
    rintro ⟨h₁, h₂⟩
    apply hp
    apply hpair p.1 p.2
    · simp [h₁]
    · simp [h₂]
  have hcross₂ : ¬ (p.1 = q.2 ∧ p.2 = q.1) := by
    rintro ⟨h₁, h₂⟩
    apply hp
    apply hpair p.1 p.2
    · simp [h₁]
    · simp [h₂]
  refine ⟨hex, ?_, ?_, hcross₁, hcross₂, ?_, ?_⟩
  · rintro ⟨h₁, h₂⟩
    exact hq (h₁.symm.trans h₂)
  · rintro ⟨h₁, h₂⟩
    exact hp (h₁.trans h₂.symm)
  · rintro ⟨h₁, h₂⟩
    exact hp (h₁.trans h₂.symm)
  · rintro ⟨h₁, h₂⟩
    exact hq (h₁.symm.trans h₂)

end
end NRRGProportionalCutoff
