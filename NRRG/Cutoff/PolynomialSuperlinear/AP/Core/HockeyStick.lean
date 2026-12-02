import NRRG.Cutoff.PolynomialSuperlinear.AP.Support.Factorization

/-!
# Hockey-stick averaging for the uniform hit-count benchmark

This module eliminates the hit-count sum from the exact AP second moment.
It proves a finite identity only; no asymptotic bound is asserted.
-/

namespace NRRGProportionalCutoff

open scoped BigOperators
noncomputable section

/-- The hockey-stick identity, expressed with a range sum. -/
theorem ap_sum_choose_range (C d : ℕ) :
    (∑ m ∈ Finset.range (C + 1), (m.choose d : ℝ)) =
      ((C + 1).choose (d + 1) : ℝ) := by
  induction C with
  | zero =>
      cases d with
      | zero => norm_num
      | succ d =>
          have hd : 1 < d + 1 + 1 := by omega
          simp [Nat.choose_eq_zero_of_lt hd]
  | succ C ih =>
      rw [Finset.sum_range_succ]
      rw [ih]
      have hpascal :
          (C + 2).choose (d + 1) =
            (C + 1).choose d + (C + 1).choose (d + 1) := by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          (Nat.choose_succ_succ (C + 1) d)
      rw [hpascal]
      push_cast
      ring

/-- Uniformly averaging a binomial coefficient over `Fin (C+1)`. -/
theorem ap_sum_choose_fin (C d : ℕ) :
    (∑ m : Fin (C + 1), (m.val.choose d : ℝ)) =
      ((C + 1).choose (d + 1) : ℝ) := by
  rw [← ap_sum_choose_range C d]
  simpa using (Fin.sum_univ_eq_sum_range
    (fun m : ℕ => (m.choose d : ℝ)) (C + 1))

/-- Averaging the inclusion probability of a fixed support size. -/
theorem ap_mean_inclusion_probability (C K d : ℕ) :
    (∑ m : Fin (C + 1),
      ((m.val.choose d : ℝ) / (K.choose d : ℝ))) =
      ((C + 1).choose (d + 1) : ℝ) / (K.choose d : ℝ) := by
  rw [← Finset.sum_div]
  rw [ap_sum_choose_fin]

/-- The exact unconditional AP second moment is a sum of four
    deterministic support weights with hockey-stick coefficients. -/
theorem benchmarkAPSecondMoment_hockeyStick {C K : ℕ}
    (hCK : C ≤ K) :
    benchmarkAPSecondMoment C K =
      ∑ d ∈ Finset.Icc 1 4,
        (((C + 1).choose (d + 1) : ℝ) /
          (((C : ℝ) + 1) * (K.choose d : ℝ))) *
          apSupportClassWeight C K d := by
  rw [benchmarkAPSecondMoment_support_factorization hCK]
  -- Distribute the benchmark normalization through both finite sums.
  rw [Finset.sum_div]
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  -- Normalize all divisions into multiplication by inverses, then
  -- factor the term independent of the sampled hit count.
  simp_rw [div_eq_mul_inv]
  have hfactor :
      (∑ m : Fin (C + 1),
        (m.val.choose d : ℝ) * (K.choose d : ℝ)⁻¹ *
          apSupportClassWeight C K d * ((C : ℝ) + 1)⁻¹) =
      (∑ m : Fin (C + 1), (m.val.choose d : ℝ)) *
        ((K.choose d : ℝ)⁻¹ * apSupportClassWeight C K d *
          ((C : ℝ) + 1)⁻¹) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hfactor, ap_sum_choose_fin]
  -- The inverse of a product is the product of the inverses.
  simp only [mul_inv_rev]
  ring

end
end NRRGProportionalCutoff
