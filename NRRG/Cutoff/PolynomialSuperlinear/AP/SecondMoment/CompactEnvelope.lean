import NRRG.Cutoff.PolynomialSuperlinear.AP.Support.SingletonLogCutoffBound

/-!
# Compact explicit AP second-moment envelope

This combines the three higher-support terms into a single quadratic
cutoff term while keeping the singleton term, which cannot in general
be absorbed into C²/K² when K is arbitrarily large.
-/

namespace NRRGProportionalCutoff
noncomputable section

/-- A compact cutoff envelope, with the singleton contribution retained. -/
theorem benchmarkAPSecondMoment_le_compact_cutoff
    (C K : ℕ) (hCK : C ≤ K) (hC : 0 < C) (hK : 4 ≤ K) :
    benchmarkAPSecondMoment C K ≤
      (1 + Real.log (K : ℝ)) / (2 * (C : ℝ) * (K : ℝ)) +
      30 * (C : ℝ) ^ 2 * (1 + Real.log (K : ℝ)) ^ 2 / (K : ℝ) ^ 2 := by
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hKr : (0 : ℝ) < K := by
    have h : 0 < K := by omega
    exact_mod_cast h
  have hKone : (1 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (show 1 ≤ K by omega)
  have hlog : 0 ≤ Real.log (K : ℝ) :=
    Real.log_nonneg hKone
  let L : ℝ := 1 + Real.log (K : ℝ)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hC2 : (1 : ℝ) ≤ (C : ℝ) ^ 2 := by nlinarith
  have htwo : 7 * L ^ 2 ≤ 7 * (C : ℝ) ^ 2 * L ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC2) (sq_nonneg L)]
  have hthree : 4 * (C : ℝ) * (4 + Real.log (K : ℝ)) ≤
      16 * (C : ℝ) ^ 2 * L ^ 2 := by
    have hfour : 4 + Real.log (K : ℝ) ≤ 4 * L := by dsimp [L]; linarith
    have hCL : 0 ≤ (C : ℝ) * L := mul_nonneg (by linarith) hL0
    have hLsq : L ≤ L ^ 2 := by nlinarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ (C : ℝ))
      (sub_nonneg.mpr hfour), mul_nonneg (sub_nonneg.mpr (by linarith :
      (0 : ℝ) ≤ (C : ℝ) - 1)) hL0,
      mul_nonneg (by linarith : (0 : ℝ) ≤ C) (sub_nonneg.mpr hLsq)]
  have hfour : (16 / 5 : ℝ) * (C : ℝ) ^ 2 ≤
      (16 / 5 : ℝ) * (C : ℝ) ^ 2 * L ^ 2 := by
    have h : 1 ≤ L ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (C : ℝ))]
  have hsum :
      7 * L ^ 2 + 4 * (C : ℝ) * (4 + Real.log (K : ℝ)) +
          (16 / 5 : ℝ) * (C : ℝ) ^ 2 ≤
      30 * (C : ℝ) ^ 2 * L ^ 2 := by
    nlinarith [sq_nonneg ((C : ℝ) * L)]
  have hden : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKr
  have hdiv :
      (7 * L ^ 2 + 4 * (C : ℝ) * (4 + Real.log (K : ℝ)) +
        (16 / 5 : ℝ) * (C : ℝ) ^ 2) / (K : ℝ) ^ 2 ≤
      (30 * (C : ℝ) ^ 2 * L ^ 2) / (K : ℝ) ^ 2 := by
    exact (div_le_div_iff₀ hden hden).2 (by nlinarith [hsum])
  have hbase := benchmarkAPSecondMoment_le_explicit_cutoff C K hCK hC hK
  dsimp [L] at hdiv
  calc
    benchmarkAPSecondMoment C K ≤ _ := hbase
    _ ≤ _ := by
      convert add_le_add_left hdiv
        ((1 + Real.log (K : ℝ)) / (2 * (C : ℝ) * (K : ℝ))) using 1 <;> ring

end
end NRRGProportionalCutoff
