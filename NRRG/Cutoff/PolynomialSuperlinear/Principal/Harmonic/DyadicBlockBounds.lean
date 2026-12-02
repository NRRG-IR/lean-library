import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.TailEndpointBounds

/-!
# Dyadic harmonic block bounds

The reciprocal-power mass in the block of ranks `K+1,...,2*K`
is trapped between the endpoint weights multiplied by the block length.
This gives an exponent-sensitive dyadic estimate without any integral
approximation and is a preparatory result for power-sum asymptotics.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- Exact endpoint bounds for the harmonic mass of the dyadic block
    `K+1, ..., 2*K`, valid for all nonnegative exponents. -/
theorem principal_harmonic_dyadic_block_bounds (K : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    (K : ℝ) * (((2 * K : ℕ) : ℝ) ^ (-s)) ≤
      harmonic (2 * K) s - harmonic K s ∧
    harmonic (2 * K) s - harmonic K s ≤
      (K : ℝ) * (((K + 1 : ℕ) : ℝ) ^ (-s)) := by
  simpa only [two_mul] using
    (principal_harmonic_tail_endpoint_bounds K K hs)

/-- A quantitative lower bound for harmonic growth across a doubling
    of the cutoff. -/
theorem principal_harmonic_dyadic_growth_lower (K : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    harmonic K s + (K : ℝ) * (((2 * K : ℕ) : ℝ) ^ (-s)) ≤
      harmonic (2 * K) s := by
  have h := (principal_harmonic_dyadic_block_bounds K hs).1
  linarith

/-- A quantitative upper bound for harmonic growth across a doubling
    of the cutoff. -/
theorem principal_harmonic_dyadic_growth_upper (K : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    harmonic (2 * K) s ≤
      harmonic K s + (K : ℝ) * (((K + 1 : ℕ) : ℝ) ^ (-s)) := by
  have h := (principal_harmonic_dyadic_block_bounds K hs).2
  linarith

end
end NRRGProportionalCutoff
