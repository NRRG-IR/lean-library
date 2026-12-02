import NRRG.Cutoff.PolynomialSuperlinear.AP.SecondMoment.CompactEnvelope

/-!
# Quadratic cutoff certificate for the AP second moment

A first polynomial-cutoff consequence of the compact finite envelope.
The logarithm remains evaluated at the actual cutoff K; no upper
bound on K is assumed. This is not yet the full superlinear asymptotic theorem.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- If K ≥ C², the compact AP second-moment envelope is bounded
by a single reciprocal-quadratic capacity term. -/
theorem benchmarkAPSecondMoment_le_quadratic_capacity
    (C K : ℕ) (hC : 0 < C) (hK : 4 ≤ K) (hcut : C ^ 2 ≤ K) :
    benchmarkAPSecondMoment C K ≤
      31 * (1 + Real.log (K : ℝ)) ^ 2 / (C : ℝ) ^ 2 := by
  have hCK : C ≤ K := by
    have hC1 : 1 ≤ C := hC
    nlinarith
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hKr : (0 : ℝ) < K := by
    exact_mod_cast (show 0 < K by omega)
  have hcutr : (C : ℝ) ^ 2 ≤ (K : ℝ) := by exact_mod_cast hcut
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hKone : (1 : ℝ) ≤ K := by
    exact_mod_cast (show 1 ≤ K by omega)
  have hlog : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hKone
  let L : ℝ := 1 + Real.log (K : ℝ)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 < L := by linarith
  have hbase := benchmarkAPSecondMoment_le_compact_cutoff C K hCK hC hK
  have hC2 : (0 : ℝ) < (C : ℝ) ^ 2 := sq_pos_of_pos hCr
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKr
  have hden1 : (0 : ℝ) < 2 * (C : ℝ) * (K : ℝ) := by positivity
  have hden2 : (0 : ℝ) < (C : ℝ) ^ 2 * (K : ℝ) ^ 2 := by positivity
  have hfirst : L / (2 * (C : ℝ) * (K : ℝ)) ≤ L ^ 2 / (C : ℝ) ^ 2 := by
    apply (div_le_div_iff₀ hden1 hC2).2
    have hCKreal : (C : ℝ) ≤ K := by exact_mod_cast hCK
    have hbound : (C : ℝ) ^ 2 ≤ 2 * (C : ℝ) * (K : ℝ) := by
      have hprod : (K : ℝ) ≤ (C : ℝ) * (K : ℝ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hC1) (le_of_lt hKr)]
      linarith
    have hLL : L ≤ L ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hL) (le_of_lt hL0)]
    calc
      L * (C : ℝ) ^ 2 ≤ L * (2 * (C : ℝ) * (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound (le_of_lt hL0)
      _ ≤ L ^ 2 * (2 * (C : ℝ) * (K : ℝ)) :=
        mul_le_mul_of_nonneg_right hLL (le_of_lt hden1)
  have hsecond :
      30 * (C : ℝ) ^ 2 * L ^ 2 / (K : ℝ) ^ 2 ≤
      30 * L ^ 2 / (C : ℝ) ^ 2 := by
    apply (div_le_div_iff₀ hK2 hC2).2
    have hfour : (C : ℝ) ^ 2 * (C : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hcutr)
        (add_nonneg (le_of_lt hKr) (le_of_lt hC2))]
    calc
      30 * (C : ℝ) ^ 2 * L ^ 2 * (C : ℝ) ^ 2 =
          (30 * L ^ 2) * ((C : ℝ) ^ 2 * (C : ℝ) ^ 2) := by ring
      _ ≤ (30 * L ^ 2) * (K : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hfour (by positivity)
      _ = 30 * L ^ 2 * (K : ℝ) ^ 2 := by ring
  dsimp [L] at hfirst hsecond
  calc
    benchmarkAPSecondMoment C K ≤ _ := hbase
    _ ≤ _ := add_le_add hfirst hsecond
    _ = _ := by ring

end
end NRRGProportionalCutoff
