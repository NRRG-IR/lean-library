import NRRG.Cutoff.PolynomialSuperlinear.AP.Support.SingletonOuterSum

/-!
# Geometry of the two-rank AP support class

We begin the analysis of W₂ by characterizing the support of two
ordered pairs. In particular, two distinct diagonal pairs contribute
to W₂, unlike the singleton class.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The support of two diagonal pairs is exactly their two-element set. -/
theorem apPairSupport_diag_diag_eq {K : ℕ} (a b : Fin K) :
    apPairSupport (a, a) (b, b) = ({a, b} : Finset (Fin K)) := by
  classical
  simp [apPairSupport]

/-- Two diagonal pairs have support cardinality two precisely when
    their ranks are distinct. -/
theorem apPairSupport_diag_diag_card_two_iff {K : ℕ} (a b : Fin K) :
    (apPairSupport (a, a) (b, b)).card = 2 ↔ a ≠ b := by
  classical
  rw [apPairSupport_diag_diag_eq]
  by_cases h : a = b
  · subst b
    simp
  · simp [h]

/-- An off-diagonal ordered pair necessarily involves at least two ranks,
    regardless of the second ordered pair. -/
theorem apPairSupport_card_ge_two_of_ne {K : ℕ}
    (p q : Fin K × Fin K) (hp : p.1 ≠ p.2) :
    2 ≤ (apPairSupport p q).card := by
  have hpos := (apPairSupport_card_range p q).1
  have hne : (apPairSupport p q).card ≠ 1 := by
    intro h
    exact hp (apPairSupport_one_first_diagonal p q h)
  omega

/-- The contribution of two distinct diagonal ordered pairs is the
    product of their reciprocal-rank weights. -/
theorem apTwoRank_diag_diag_term {C K : ℕ} (a b : Fin K) (h : a ≠ b) :
    (if (apPairSupport (a, a) (b, b)).card = 2 then
        rankErrorWeight C (fun _ => (0 : ℝ)) (a, a) *
          rankErrorWeight C (fun _ => (0 : ℝ)) (b, b)
      else 0) =
      rankErrorWeight C (fun _ => (0 : ℝ)) (a, a) *
        rankErrorWeight C (fun _ => (0 : ℝ)) (b, b) := by
  simp [(apPairSupport_diag_diag_card_two_iff a b).2 h]

end
end NRRGProportionalCutoff
