import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.LocalMass

/-!
# Coordinate-wise formula for two-rank AP support mass

An exact, finite reduction of the local two-rank contribution to four
coordinate-membership tests and two support-occurrence tests.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The four coordinates of the ordered-pair interaction lie in `{a,b}`. -/
def apPairCoordinatesIn {K : ℕ} (p q : Fin K × Fin K)
    (a b : Fin K) : Prop :=
  p.1 ∈ ({a, b} : Finset (Fin K)) ∧
  p.2 ∈ ({a, b} : Finset (Fin K)) ∧
  q.1 ∈ ({a, b} : Finset (Fin K)) ∧
  q.2 ∈ ({a, b} : Finset (Fin K))

/-- The prescribed rank occurs in at least one of the four coordinates. -/
def apPairContainsRank {K : ℕ} (p q : Fin K × Fin K)
    (r : Fin K) : Prop :=
  r = p.1 ∨ r = p.2 ∨ r = q.1 ∨ r = q.2

/-- Exact two-rank support in coordinate form. -/
theorem apPairSupport_eq_pair_coordinates {K : ℕ}
    (p q : Fin K × Fin K) (a b : Fin K) (hab : a ≠ b) :
    apPairSupport p q = ({a, b} : Finset (Fin K)) ↔
      apPairCoordinatesIn p q a b ∧
      apPairContainsRank p q a ∧ apPairContainsRank p q b := by
  rw [apPairSupport_eq_pair_iff p q a b hab]
  rw [apPairSupport_subset_pair_iff p q a b]
  simp only [apPairCoordinatesIn, apPairContainsRank, mem_apPairSupport_iff]

open scoped Classical in
/-- Local mass as a sum whose conditions refer only to the four coordinates. -/
theorem apTwoRankLocalMass_coordinate_formula (C K : ℕ)
    (a b : Fin K) (hab : a ≠ b) :
    apTwoRankLocalMass C K a b =
      ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
        if apPairCoordinatesIn p q a b ∧
            apPairContainsRank p q a ∧ apPairContainsRank p q b then
          rankErrorWeight C (fun _ => 0) p *
            rankErrorWeight C (fun _ => 0) q
        else 0 := by
  classical
  unfold apTwoRankLocalMass
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  have heq := apPairSupport_eq_pair_coordinates p q a b hab
  by_cases h : apPairSupport p q = ({a, b} : Finset (Fin K))
  · have hc : apPairCoordinatesIn p q a b ∧
        apPairContainsRank p q a ∧ apPairContainsRank p q b := heq.mp h
    simp [h, hc]
  · have hc : ¬(apPairCoordinatesIn p q a b ∧
        apPairContainsRank p q a ∧ apPairContainsRank p q b) :=
      fun hh => h (heq.mpr hh)
    simp [h, hc]

end
end NRRGProportionalCutoff
