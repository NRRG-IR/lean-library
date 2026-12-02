import NRRG.Cutoff.PolynomialSuperlinear.AP.Ceiling.LogTwoScaleEnvelope

/-!
# Reciprocal denominator transfer for polynomial ceiling cutoffs

The ceiling cutoff is at least the real polynomial cutoff.  Hence its
reciprocal and squared reciprocal are bounded above by the corresponding
real-power reciprocals.  These inequalities are the denominator half of
the AP second-moment envelope transfer.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- A positive lower bound on a cutoff transfers to reciprocal denominators. -/
theorem ap_reciprocal_cutoff_transfer {a k : ℝ}
    (ha : 0 < a) (hak : a ≤ k) :
    1 / k ≤ 1 / a := by
  have hk : 0 < k := lt_of_lt_of_le ha hak
  apply (div_le_div_iff₀ hk ha).2
  nlinarith

/-- The corresponding squared reciprocal bound. -/
theorem ap_squared_reciprocal_cutoff_transfer {a k : ℝ}
    (ha : 0 < a) (hak : a ≤ k) :
    1 / k ^ 2 ≤ 1 / a ^ 2 := by
  have hk : 0 < k := lt_of_lt_of_le ha hak
  have hsquare : a ^ 2 ≤ k ^ 2 := by nlinarith
  have hapos : 0 < a ^ 2 := sq_pos_of_pos ha
  have hkpos : 0 < k ^ 2 := sq_pos_of_pos hk
  apply (div_le_div_iff₀ hkpos hapos).2
  nlinarith

/-- Both reciprocal bounds for the natural ceiling of `C ^ p`. -/
theorem ap_polynomial_ceil_reciprocal_bounds (C p : ℝ)
    (hC : 1 ≤ C) (hp : 0 ≤ p) :
    (1 / (Nat.ceil (C ^ p) : ℝ) ≤ 1 / C ^ p) ∧
    (1 / (Nat.ceil (C ^ p) : ℝ) ^ 2 ≤ 1 / (C ^ p) ^ 2) := by
  have hpow : 0 < C ^ p :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) hC) p
  have hceil := (ap_polynomial_ceil_sandwich C p hC hp).1
  exact ⟨ap_reciprocal_cutoff_transfer hpow hceil,
    ap_squared_reciprocal_cutoff_transfer hpow hceil⟩

end
end NRRGProportionalCutoff
