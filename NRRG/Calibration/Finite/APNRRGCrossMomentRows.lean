import NRRG.Calibration.Finite.APNRRGCrossMomentContraction

/-! Row reduction of the mixed moment, with arbitrary rank weights.
The remaining prefix sums can be evaluated by a cumulative scan. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

/-- The weighted prefix through rank r, including r. -/
def crossMomentPrefix {K : ℕ} (w : Fin K → ℝ) (r : Fin K) : ℝ :=
  ∑ t : Fin K, prefixWeight r t * w t

/-- Contract the ordered-pair row after singleton contraction. -/
theorem crossMoment_row_reduction {K : ℕ} (r : Fin K)
    (q : ℕ → ℝ) (w : Fin K → ℝ) :
    (∑ t : Fin K, prefixWeight r t *
      (q (({r,t} : Finset (Fin K)).card + 1) * (∑ u : Fin K, w u) +
        (q ({r,t} : Finset (Fin K)).card - q (({r,t} : Finset (Fin K)).card + 1)) *
          (∑ u ∈ ({r,t} : Finset (Fin K)), w u))) =
      rank r * (q 3 * (∑ u : Fin K, w u) + (q 2 - q 3) * w r) +
      (q 2 - q 3) * crossMomentPrefix w r +
      ((q 2 - q 3) * (∑ u : Fin K, w u) + (q 1 - 3 * q 2 + 2 * q 3) * w r) := by
  classical
  let W := ∑ u : Fin K, w u
  let B := q 3 * W + (q 2 - q 3) * w r
  let D := (q 2 - q 3) * W + (q 1 - 3 * q 2 + 2 * q 3) * w r
  calc
    _ = ∑ t : Fin K, (prefixWeight r t * B +
        (q 2 - q 3) * (prefixWeight r t * w t) +
        (if t = r then D else 0)) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases he : t = r
      · subst t
        simp [prefixWeight, B, D, W]
        ring
      · have hrt : r ≠ t := Ne.symm he
        have hc : ({r,t} : Finset (Fin K)).card = 2 := by simp [hrt]
        have hs : (∑ u ∈ ({r,t} : Finset (Fin K)), w u) = w r + w t := by simp [hrt]
        rw [hc, hs]
        simp only [ite_eq_right he, add_zero]
        change prefixWeight r t * (q 3 * W + (q 2 - q 3) * (w r + w t)) = _
        dsimp [B]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, prefixWeight_total]
      have hd : (∑ t : Fin K, if t = r then D else 0) = D := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro t _ ht
          simp [ht]
        · simp
      rw [hd]
      rfl

/-- Exact conditional mixed moment as a single sum of weighted prefixes. -/
theorem conditional_ap_nrrg_cross_moment_rows {C K m : ℕ}
    (hm : m ≤ K) (s : ℝ) :
    maskMean K m (fun R => ap C R * nrrg C s R) =
      ∑ r : Fin K,
        (rank r * (crossMomentInclusion K m 3 * (∑ u : Fin K, normalizedWeight C K s u) +
          (crossMomentInclusion K m 2 - crossMomentInclusion K m 3) * normalizedWeight C K s r) +
        (crossMomentInclusion K m 2 - crossMomentInclusion K m 3) *
          crossMomentPrefix (normalizedWeight C K s) r +
        ((crossMomentInclusion K m 2 - crossMomentInclusion K m 3) *
          (∑ u : Fin K, normalizedWeight C K s u) +
          (crossMomentInclusion K m 1 - 3 * crossMomentInclusion K m 2 +
            2 * crossMomentInclusion K m 3) * normalizedWeight C K s r)) /
          ((C : ℝ) * rank r) := by
  classical
  rw [conditional_ap_nrrg_cross_moment_contracted hm s, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  let q := crossMomentInclusion K m
  let w := normalizedWeight C K s
  let W := ∑ u : Fin K, w u
  let F := fun t : Fin K => q (({r,t} : Finset (Fin K)).card + 1) * W +
    (q ({r,t} : Finset (Fin K)).card - q (({r,t} : Finset (Fin K)).card + 1)) *
      (∑ u ∈ ({r,t} : Finset (Fin K)), w u)
  calc
    _ = (∑ t : Fin K, prefixWeight r t * F t) / ((C : ℝ) * rank r) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t _
      change (if t ≤ r then 1 / ((C : ℝ) * ((r.val : ℝ) + 1)) else 0) * F t = _
      by_cases ht : t ≤ r
      · simp [ht, prefixWeight, rank, div_eq_mul_inv, mul_comm]
      · simp [ht, prefixWeight]
    _ = _ := by
      dsimp only [F, W]
      rw [crossMoment_row_reduction]

end
end NRRGProportionalCutoff
