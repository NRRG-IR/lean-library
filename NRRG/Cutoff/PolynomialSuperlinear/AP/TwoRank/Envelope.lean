import NRRG.Cutoff.PolynomialSuperlinear.AP.TwoRank.GlobalExact

/-!
# Two-rank AP support mass: positivity and a sevenfold envelope

For two ranks a < b, put x = 1/(C(a+1)) and y = 1/(C(b+1)).
The exact local mass is 4*x*y + 3*y^2.  Since 0 <= y <= x,
this is at most 7*x*y.  This module formalizes the pointwise
inequality and its finite-sum consequence.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

private theorem twoRank_quadratic_envelope (x y : ℝ)
    (hy : 0 ≤ y) (hxy : y ≤ x) :
    4 * x * y + 3 * y ^ 2 ≤ 7 * x * y := by
  have h : 0 ≤ (x - y) * y := mul_nonneg (sub_nonneg.mpr hxy) hy
  nlinarith

private theorem twoRank_reciprocal_order (C K : ℕ) (hC : 0 < C)
    (a b : Fin K) (hab : a < b) :
    1 / ((C : ℝ) * ((b.val : ℝ) + 1)) ≤
      1 / ((C : ℝ) * ((a.val : ℝ) + 1)) := by
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have ha : (0 : ℝ) < (C : ℝ) * ((a.val : ℝ) + 1) := by positivity
  have hb : (0 : ℝ) < (C : ℝ) * ((b.val : ℝ) + 1) := by positivity
  apply (div_le_div_iff₀ hb ha).2
  have hval : (a.val : ℝ) ≤ (b.val : ℝ) := by
    exact_mod_cast (Nat.le_of_lt (Fin.lt_def.mp hab))
  nlinarith

/-- Each increasing pair contributes at most seven times the product
of its two reciprocal-rank weights. -/
theorem apTwoRank_pair_seven_envelope (C K : ℕ) (hC : 0 < C)
    (a b : Fin K) (hab : a < b) :
    4 * (1 / ((C : ℝ) * ((a.val : ℝ) + 1))) *
        (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) +
      3 * (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) ^ 2 ≤
    7 * (1 / ((C : ℝ) * ((a.val : ℝ) + 1))) *
        (1 / ((C : ℝ) * ((b.val : ℝ) + 1))) := by
  have hy : 0 ≤ 1 / ((C : ℝ) * ((b.val : ℝ) + 1)) := by positivity
  exact twoRank_quadratic_envelope _ _ hy
    (twoRank_reciprocal_order C K hC a b hab)

/-- The complete cardinality-two class is bounded by a single
positive increasing-pair reciprocal-product sum. -/
theorem apSupportClassWeight_two_seven_envelope (C K : ℕ) (hC : 0 < C) :
    apSupportClassWeight C K 2 ≤
      ∑ p ∈ apTwoRankIncreasingPairs K,
        7 * (1 / ((C : ℝ) * ((p.1.val : ℝ) + 1))) *
          (1 / ((C : ℝ) * ((p.2.val : ℝ) + 1))) := by
  rw [apSupportClassWeight_two_exact]
  apply Finset.sum_le_sum
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  exact apTwoRank_pair_seven_envelope C K hC p.1 p.2 hlt

end
end NRRGProportionalCutoff
