import NRRG.Calibration.Finite.APNRRGCovariance

/-! Contract the third rank sum in the AP–NRRG mixed moment.
The contraction applies to arbitrary containment sets and rank weights. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

/-- A singleton either preserves the cardinality of a containment set
or increases it by exactly one. -/
theorem crossMoment_union_singleton_card {K : ℕ}
    (S : Finset (Fin K)) (u : Fin K) :
    (S ∪ {u}).card = if u ∈ S then S.card else S.card + 1 := by
  rw [Finset.union_comm, Finset.singleton_union]
  by_cases hu : u ∈ S
  · rw [ite_eq_left hu, Finset.insert_eq_of_mem hu]
  · rw [ite_eq_right hu, Finset.card_insert_of_notMem hu]

/-- Contract an arbitrary cardinality-dependent inclusion coefficient
against a linear rank-weight sum. -/
theorem crossMoment_singleton_contraction {K : ℕ}
    (S : Finset (Fin K)) (q : ℕ → ℝ) (w : Fin K → ℝ) :
    (∑ u : Fin K, q (S ∪ {u}).card * w u) =
      q (S.card + 1) * (∑ u : Fin K, w u) +
        (q S.card - q (S.card + 1)) * (∑ u ∈ S, w u) := by
  classical
  calc
    _ = ∑ u : Fin K, (q (S.card + 1) * w u +
        (if u ∈ S then (q S.card - q (S.card + 1)) * w u else 0)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [crossMoment_union_singleton_card]
      by_cases hu : u ∈ S
      · rw [ite_eq_left hu, ite_eq_left hu]
        ring
      · simp [hu]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
      have hfilter : Finset.univ.filter (fun u : Fin K => u ∈ S) = S := by
        ext u
        simp
      rw [hfilter, ← Finset.mul_sum]

/-- Conditional inclusion coefficient for a containment set of size d. -/
def crossMomentInclusion (K m d : ℕ) : ℝ :=
  (m.choose d : ℝ) / (K.choose d : ℝ)

/-- The conditional mixed moment requires only an ordered-pair sum,
with a full weight sum and a local containment-set correction. -/
theorem conditional_ap_nrrg_cross_moment_contracted {C K m : ℕ}
    (hm : m ≤ K) (s : ℝ) :
    maskMean K m (fun R => ap C R * nrrg C s R) =
      ∑ p : Fin K × Fin K,
        (if p.2 ≤ p.1 then 1 / ((C : ℝ) * ((p.1.val : ℝ) + 1)) else 0) *
          (crossMomentInclusion K m (({p.1,p.2} : Finset (Fin K)).card + 1) *
              (∑ u : Fin K, normalizedWeight C K s u) +
            (crossMomentInclusion K m ({p.1,p.2} : Finset (Fin K)).card -
              crossMomentInclusion K m (({p.1,p.2} : Finset (Fin K)).card + 1)) *
              (∑ u ∈ ({p.1,p.2} : Finset (Fin K)), normalizedWeight C K s u)) := by
  classical
  rw [conditional_ap_nrrg_cross_moment_exact hm s]
  apply Finset.sum_congr rfl
  intro p _
  let S : Finset (Fin K) := {p.1,p.2}
  let a : ℝ := if p.2 ≤ p.1 then 1 / ((C : ℝ) * ((p.1.val : ℝ) + 1)) else 0
  let q := crossMomentInclusion K m
  let w := normalizedWeight C K s
  change (∑ u : Fin K, q (S ∪ {u}).card * (a * w u)) =
    a * (q (S.card + 1) * (∑ u : Fin K, w u) +
      (q S.card - q (S.card + 1)) * (∑ u ∈ S, w u))
  calc
    _ = a * (∑ u : Fin K, q (S ∪ {u}).card * w u) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by rw [crossMoment_singleton_contraction]

end
end NRRGProportionalCutoff
