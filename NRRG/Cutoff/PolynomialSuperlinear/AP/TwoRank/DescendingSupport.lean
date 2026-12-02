import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.FiniteEnumeration

/-!
# Descending-pair support saturation

For two distinct ranks `a < b`, the descending ordered pair `(b,a)`
already contains both ranks. Pairing it with any ordered pair whose
coordinates lie in `{a,b}` therefore produces exactly that support.

This is a structural step toward identifying the finite nine-interaction
sum with `apTwoRankLocalMass`.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- A descending ordered pair, combined with any pair supported on the
same two ranks, has exactly the prescribed two-rank support. -/
theorem apPairSupport_descending_of_coordinates {K : ℕ}
    (a b : Fin K) (hab : a < b) (q : Fin K × Fin K)
    (hq1 : q.1 ∈ ({a, b} : Finset (Fin K)))
    (hq2 : q.2 ∈ ({a, b} : Finset (Fin K))) :
    apPairSupport (b, a) q = ({a, b} : Finset (Fin K)) := by
  apply (apPairSupport_eq_pair_iff (b, a) q a b (ne_of_lt hab)).2
  constructor
  · exact (apPairSupport_subset_pair_iff (b, a) q a b).2
      ⟨by simp, by simp, hq1, hq2⟩
  constructor
  · exact (mem_apPairSupport_iff a (b, a) q).2 (Or.inr (Or.inl rfl))
  · exact (mem_apPairSupport_iff b (b, a) q).2 (Or.inl rfl)

/-- The descending pair and the lower diagonal have two-rank support. -/
theorem apPairSupport_descending_lower {K : ℕ}
    (a b : Fin K) (hab : a < b) :
    apPairSupport (b, a) (a, a) = ({a, b} : Finset (Fin K)) := by
  apply apPairSupport_descending_of_coordinates a b hab (a, a)
  · simp
  · simp

/-- The descending pair and the upper diagonal have two-rank support. -/
theorem apPairSupport_descending_upper_coordinates {K : ℕ}
    (a b : Fin K) (hab : a < b) :
    apPairSupport (b, a) (b, b) = ({a, b} : Finset (Fin K)) := by
  apply apPairSupport_descending_of_coordinates a b hab (b, b)
  · simp
  · simp

/-- Two descending ordered pairs still have the same two-rank support. -/
theorem apPairSupport_descending_self {K : ℕ}
    (a b : Fin K) (hab : a < b) :
    apPairSupport (b, a) (b, a) = ({a, b} : Finset (Fin K)) := by
  apply apPairSupport_descending_of_coordinates a b hab (b, a)
  · simp
  · simp

end
end NRRGProportionalCutoff
