import NRRG.Cutoff.PolynomialSuperlinear.AP.ThreeRank.Geometry

/-!
# Three-rank overlap geometry

If two off-diagonal ordered pairs jointly occupy exactly three ranks,
they share at least one rank. This is the combinatorial prerequisite for
a support-sensitive estimate of the three-rank AP second moment.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- If two off-diagonal pairs have three-rank union, one of their
    coordinates must coincide. -/
theorem apThreeRank_offdiagonal_share_coordinate {K : ℕ}
    (p q : Fin K × Fin K)
    (h3 : (apPairSupport p q).card = 3)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2 := by
  classical
  by_contra h
  push Not at h
  rcases h with ⟨h11, h12, h21, h22⟩
  have hd : Disjoint ({p.1, p.2} : Finset (Fin K))
      ({q.1, q.2} : Finset (Fin K)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · exact h11 (hx.symm.trans hy)
      · exact h12 (hx.symm.trans hy)
    · rcases hy with hy | hy
      · exact h21 (hx.symm.trans hy)
      · exact h22 (hx.symm.trans hy)
  have hc : (apPairSupport p q).card = 4 := by
    rw [apPairSupport, Finset.card_union_of_disjoint hd]
    simp [hp, hq]
  omega

end
end NRRGProportionalCutoff
