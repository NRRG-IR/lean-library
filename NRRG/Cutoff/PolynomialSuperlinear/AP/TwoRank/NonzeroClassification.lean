import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.DescendingSupport

/-!
# Classification of nonzero ordered-pair weights on a two-rank support

For `a < b`, an ordered pair with both coordinates in `{a,b}` is
one of four possibilities. The increasing possibility `(a,b)` has
zero error weight, so any nonzero weight must come from the lower
diagonal, upper diagonal, or descending pair.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Every ordered pair with coordinates in `{a,b}` is one of four pairs. -/
theorem apTwoRank_pair_four_cases {K : ℕ} (a b : Fin K)
    (p : Fin K × Fin K)
    (h1 : p.1 ∈ ({a, b} : Finset (Fin K)))
    (h2 : p.2 ∈ ({a, b} : Finset (Fin K))) :
    p = (a, a) ∨ p = (a, b) ∨ p = (b, a) ∨ p = (b, b) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · left
    exact Prod.ext h1 h2
  · right; left
    exact Prod.ext h1 h2
  · right; right; left
    exact Prod.ext h1 h2
  · right; right; right
    exact Prod.ext h1 h2

/-- The increasing pair is the only candidate excluded by nonzero weight. -/
theorem apTwoRank_nonzero_pair_three_cases {C K : ℕ} (a b : Fin K)
    (hab : a < b) (p : Fin K × Fin K)
    (h1 : p.1 ∈ ({a, b} : Finset (Fin K)))
    (h2 : p.2 ∈ ({a, b} : Finset (Fin K)))
    (hw : rankErrorWeight C (fun _ => (0 : ℝ)) p ≠ 0) :
    p = (a, a) ∨ p = (b, a) ∨ p = (b, b) := by
  rcases apTwoRank_pair_four_cases a b p h1 h2 with h | h | h | h
  · exact Or.inl h
  · exfalso
    apply hw
    rw [h]
    exact rankErrorWeight_zero_of_lt a b hab
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Both nonzero factors of a local interaction lie among three pairs. -/
theorem apTwoRank_nonzero_interaction_three_cases {C K : ℕ}
    (a b : Fin K) (hab : a < b) (p q : Fin K × Fin K)
    (hs : apPairSupport p q = ({a, b} : Finset (Fin K)))
    (hp : rankErrorWeight C (fun _ => (0 : ℝ)) p ≠ 0)
    (hq : rankErrorWeight C (fun _ => (0 : ℝ)) q ≠ 0) :
    (p = (a, a) ∨ p = (b, a) ∨ p = (b, b)) ∧
    (q = (a, a) ∨ q = (b, a) ∨ q = (b, b)) := by
  have hcoords := (apPairSupport_subset_pair_iff p q a b).mp
    (by rw [hs])
  rcases hcoords with ⟨hp1, hp2, hq1, hq2⟩
  exact ⟨apTwoRank_nonzero_pair_three_cases a b hab p hp1 hp2 hp,
    apTwoRank_nonzero_pair_three_cases a b hab q hq1 hq2 hq⟩

end
end NRRGProportionalCutoff
