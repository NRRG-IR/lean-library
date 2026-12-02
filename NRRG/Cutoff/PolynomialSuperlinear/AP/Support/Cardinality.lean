import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.BenchmarkExactMoment

/-!
# Four-rank support of the exact AP second moment

The two ordered rank pairs appearing in the exact second-moment formula
involve at most four distinct ranks. This finite combinatorial fact is
independent of the cutoff growth regime and prepares a decomposition
by support cardinality (one, two, three, or four).
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- Distinct ranks involved in a product of two ordered-pair AP terms. -/
def apPairSupport {K : ℕ} (p q : Fin K × Fin K) : Finset (Fin K) :=
  ({p.1, p.2} : Finset (Fin K)) ∪ {q.1, q.2}

/-- Any pair of ranks contains at most two distinct positions. -/
theorem apTwoRanks_card_le_two {K : ℕ} (a b : Fin K) :
    ({a, b} : Finset (Fin K)).card ≤ 2 := by
  classical
  calc
    ({a, b} : Finset (Fin K)).card ≤ ({b} : Finset (Fin K)).card + 1 := by
      simpa only [Finset.insert_eq] using
        (Finset.card_insert_le (s := ({b} : Finset (Fin K))) a)
    _ = 2 := by simp

/-- The support of any term in the exact AP second moment has at most four ranks. -/
theorem apPairSupport_card_le_four {K : ℕ} (p q : Fin K × Fin K) :
    (apPairSupport p q).card ≤ 4 := by
  classical
  unfold apPairSupport
  have hp := apTwoRanks_card_le_two p.1 p.2
  have hq := apTwoRanks_card_le_two q.1 q.2
  have hu := Finset.card_union_le
    ({p.1, p.2} : Finset (Fin K)) ({q.1, q.2} : Finset (Fin K))
  omega

/-- When a rank pair exists, its support is nonempty. -/
theorem apPairSupport_nonempty {K : ℕ} (p q : Fin K × Fin K) :
    (apPairSupport p q).Nonempty := by
  classical
  refine ⟨p.1, ?_⟩
  simp [apPairSupport]

/-- The exact moment's support cardinality is between one and four. -/
theorem apPairSupport_card_range {K : ℕ} (p q : Fin K × Fin K) :
    1 ≤ (apPairSupport p q).card ∧ (apPairSupport p q).card ≤ 4 := by
  constructor
  · exact Finset.one_le_card.mpr (apPairSupport_nonempty p q)
  · exact apPairSupport_card_le_four p q

end
end NRRGProportionalCutoff
