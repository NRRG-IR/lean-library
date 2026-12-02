import NRRG.Cutoff.PolynomialSuperlinear.AP.Support.Cardinality

/-!
# Decomposition of the exact AP second moment by support cardinality

This module partitions the two ordered-rank-pair sum into disjoint
classes indexed by the number of distinct ranks (1, 2, 3, or 4).
No asymptotic estimate is asserted here.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The contribution of terms involving exactly `d` distinct ranks,
conditional on the hit count `m`. -/
def apSupportClassMoment (C K m d : ℕ) : ℝ :=
  ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
    if (apPairSupport p q).card = d then
      ((m.choose (apPairSupport p q).card : ℝ) /
        (K.choose (apPairSupport p q).card : ℝ)) *
        (rankErrorWeight C (fun _ => 0) p *
          rankErrorWeight C (fun _ => 0) q)
    else 0

/-- A single ordered-pair product belongs to exactly one of the
four possible support-cardinality classes. -/
theorem apSupport_partition_term {K : ℕ} (p q : Fin K × Fin K)
    (f : ℕ → ℝ) :
    (∑ d ∈ Finset.Icc 1 4,
      if (apPairSupport p q).card = d then f d else 0) =
      f (apPairSupport p q).card := by
  classical
  have hr := apPairSupport_card_range p q
  have hs :
      (∑ d ∈ Finset.Icc 1 4,
        if (apPairSupport p q).card = d then f d else 0) =
        (if (apPairSupport p q).card = (apPairSupport p q).card then
          f (apPairSupport p q).card else 0) := by
    apply Finset.sum_eq_single (apPairSupport p q).card
    · intro d hd hne
      simp [Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr hr))
  simpa only [ite_true] using hs


/-- The exact conditional rank-pair sum splits into four disjoint
support-cardinality classes. -/
theorem apSupportClassMoment_sum (C K m : ℕ) :
    (∑ d ∈ Finset.Icc 1 4, apSupportClassMoment C K m d) =
      ∑ p : Fin K × Fin K, ∑ q : Fin K × Fin K,
        ((m.choose (apPairSupport p q).card : ℝ) /
          (K.choose (apPairSupport p q).card : ℝ)) *
          (rankErrorWeight C (fun _ => 0) p *
            rankErrorWeight C (fun _ => 0) q) := by
  classical
  simp only [apSupportClassMoment]
  rw [Finset.sum_comm]
  congr 1
  funext p
  rw [Finset.sum_comm]
  congr 1
  funext q
  exact apSupport_partition_term p q (fun d =>
    ((m.choose (apPairSupport p q).card : ℝ) /
      (K.choose (apPairSupport p q).card : ℝ)) *
      (rankErrorWeight C (fun _ => 0) p *
        rankErrorWeight C (fun _ => 0) q))

/-- The benchmark AP second moment is the hit-count average of the
four support-cardinality contributions. -/
theorem benchmarkAPSecondMoment_support_decomposition {C K : ℕ}
    (hCK : C ≤ K) :
    benchmarkAPSecondMoment C K =
      (∑ m : Fin (C + 1),
        ∑ d ∈ Finset.Icc 1 4,
          apSupportClassMoment C K m.val d) / ((C : ℝ) + 1) := by
  rw [benchmarkAPSecondMoment_exact hCK]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [apSupportClassMoment_sum]
  rfl

end
end NRRGProportionalCutoff
