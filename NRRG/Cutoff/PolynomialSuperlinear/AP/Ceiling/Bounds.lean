import NRRG.Cutoff.PolynomialSuperlinear.AP.Logarithmic.LogCutoffTransfer

/-!
# Real-power ceiling cutoff bounds

For capacity `C ≥ 1` and exponent `p > 0`, the natural-number cutoff
`⌈C^p⌉₊` lies between `C^p` and `2 C^p`.  The logarithmic
transfer lemma then bounds the log at this integer cutoff.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- The natural ceiling of a positive real number is at most twice that
number once the number is at least one. -/
theorem ap_nat_ceil_two_mul_bound {x : ℝ} (hx : 1 ≤ x) :
    x ≤ (Nat.ceil x : ℝ) ∧ (Nat.ceil x : ℝ) ≤ 2 * x := by
  constructor
  · exact Nat.le_ceil x
  · have hlt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
    linarith

/-- The real-power cutoff is bounded by its natural ceiling and by twice
its real value. -/
theorem ap_polynomial_ceil_sandwich (C p : ℝ)
    (hC : 1 ≤ C) (hp : 0 ≤ p) :
    C ^ p ≤ (Nat.ceil (C ^ p) : ℝ) ∧
      (Nat.ceil (C ^ p) : ℝ) ≤ 2 * C ^ p := by
  have hpow : 1 ≤ C ^ p := Real.one_le_rpow hC hp
  exact ap_nat_ceil_two_mul_bound hpow

/-- The squared logarithmic envelope at the ceiling cutoff is bounded
by the corresponding envelope at twice the real-power cutoff. -/
theorem ap_polynomial_ceil_log_sq_bound (C p : ℝ)
    (hC : 1 ≤ C) (hp : 0 ≤ p) :
    (1 + Real.log (Nat.ceil (C ^ p) : ℝ)) ^ 2 ≤
      (1 + Real.log (2 * C ^ p)) ^ 2 := by
  have hpow : 1 ≤ C ^ p := Real.one_le_rpow hC hp
  obtain ⟨hlower, hupper⟩ := ap_polynomial_ceil_sandwich C p hC hp
  exact ap_log_cutoff_sandwich hpow hlower hupper

end
end NRRGProportionalCutoff
