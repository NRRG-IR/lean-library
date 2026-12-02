import NRRG.Cutoff.PolynomialSuperlinear.AP.Support.SingletonSupport

/-!
# Collapse of the inner sum in the singleton-support AP class

For each fixed ordered rank pair p, the singleton-support condition
allows at most one ordered rank pair q. This is a finite combinatorial
reduction toward the exact evaluation of W₁.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- A singleton support forces the second pair to be the diagonal pair
at the first coordinate of the first pair. -/
theorem apPairSupport_one_right_unique {K : ℕ}
    (p q : Fin K × Fin K)
    (h : (apPairSupport p q).card = 1) :
    q = (p.1, p.1) := by
  obtain ⟨r, hp, hq⟩ := (apPairSupport_card_one_iff p q).mp h
  have hr : r = p.1 := by
    have heq := congrArg Prod.fst hp
    exact heq.symm
  simpa only [hr] using hq

/-- If the first pair is not diagonal, no second pair can give
singleton support. -/
theorem apPairSupport_one_first_diagonal {K : ℕ}
    (p q : Fin K × Fin K)
    (h : (apPairSupport p q).card = 1) :
    p.1 = p.2 := by
  obtain ⟨r, hp, _⟩ := (apPairSupport_card_one_iff p q).mp h
  have h1 := congrArg Prod.fst hp
  have h2 := congrArg Prod.snd hp
  exact h1.trans h2.symm

/-- The singleton-support inner sum vanishes when the first pair
is off the diagonal. -/
theorem apSingleton_inner_off_diagonal {C K : ℕ}
    (p : Fin K × Fin K) (hp : p.1 ≠ p.2) :
    (∑ q : Fin K × Fin K,
      if (apPairSupport p q).card = 1 then
        rankErrorWeight C (fun _ => (0 : ℝ)) p *
          rankErrorWeight C (fun _ => (0 : ℝ)) q
      else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro q _
  have hn : (apPairSupport p q).card ≠ 1 := by
    intro h
    exact hp (apPairSupport_one_first_diagonal p q h)
  simp [hn]

/-- For a diagonal first pair, the inner singleton-support sum
contains precisely the identical diagonal second pair. -/
theorem apSingleton_inner_diagonal {C K : ℕ} (r : Fin K) :
    (∑ q : Fin K × Fin K,
      if (apPairSupport (r, r) q).card = 1 then
        rankErrorWeight C (fun _ => (0 : ℝ)) (r, r) *
          rankErrorWeight C (fun _ => (0 : ℝ)) q
      else 0) =
    rankErrorWeight C (fun _ => (0 : ℝ)) (r, r) *
      rankErrorWeight C (fun _ => (0 : ℝ)) (r, r) := by
  classical
  have hs :
      (∑ q : Fin K × Fin K,
        if (apPairSupport (r, r) q).card = 1 then
          rankErrorWeight C (fun _ => (0 : ℝ)) (r, r) *
            rankErrorWeight C (fun _ => (0 : ℝ)) q
        else 0) =
      (if (apPairSupport (r, r) (r, r)).card = 1 then
        rankErrorWeight C (fun _ => (0 : ℝ)) (r, r) *
          rankErrorWeight C (fun _ => (0 : ℝ)) (r, r)
      else 0) := by
    apply Finset.sum_eq_single (r, r)
    · intro q _ hq
      have hn : (apPairSupport (r, r) q).card ≠ 1 := by
        intro h
        exact hq (apPairSupport_one_right_unique (r, r) q h)
      simp [hn]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  simpa only [apPairSupport_diag_diag_card, ite_true] using hs

end
end NRRGProportionalCutoff
