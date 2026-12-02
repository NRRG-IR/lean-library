import NRRG.Cutoff.PolynomialSuperlinear.Principal.OffDiagonal.SubcriticalAsymptotics

/-! # Subcritical Asymptotics -/

open Filter
open scoped Topology

namespace NRRGProportionalCutoff
noncomputable section

/-- Diagonal coefficient at the rounded polynomial cutoff. -/
def principalDiagonalPolynomialCoeff (p : ℝ) (C : ℕ) : ℝ :=
  let K := Nat.ceil ((C : ℝ) ^ p)
  (C : ℝ) / (2 * (K : ℝ)) -
    (C : ℝ) * ((C : ℝ) - 1) / (3 * (K : ℝ) * ((K : ℝ) - 1))

/-- Exact normalization using the two subcritical harmonic sums. -/
theorem principal_diagonal_subcritical_normalization
    (p s : ℝ) (C : ℕ) (hC : 1 ≤ C) :
    let K := Nat.ceil ((C : ℝ) ^ p)
    (principalDiagonalPolynomialCoeff p C / (C : ℝ) ^ (1 - p)) *
      ((harmonic K (2 * s) / (K : ℝ) ^ (1 - 2 * s)) *
        ((K : ℝ) / (C : ℝ) ^ p) ^ (1 - 2 * s)) /
      (harmonic C s / (C : ℝ) ^ (1 - s)) ^ 2 =
    (C : ℝ) ^ (1 + 2 * s * (p - 1)) *
      (principalDiagonalPolynomialCoeff p C *
        (harmonic K (2 * s) / harmonic C s ^ 2)) := by
  dsimp only
  have hc : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hk : 0 < (Nat.ceil ((C : ℝ) ^ p) : ℝ) :=
    (Real.rpow_pos_of_pos hc p).trans_le (Nat.le_ceil _)
  have hh := principal_harmonic_pos C s hC
  have he : ((C : ℝ) ^ (1 - s)) ^ 2 =
      (C : ℝ) ^ (1 + 2 * s * (p - 1)) *
        ((C : ℝ) ^ (1 - p) * (C : ℝ) ^ (p * (1 - 2 * s))) := by
    rw [pow_two, ← Real.rpow_add hc, ← Real.rpow_add hc, ← Real.rpow_add hc]
    congr 1; ring
  rw [Real.div_rpow hk.le (Real.rpow_nonneg hc.le p), ← Real.rpow_mul hc.le]
  generalize principalDiagonalPolynomialCoeff p C = a
  rw [div_pow, he]
  field_simp [ne_of_gt hh, ne_of_gt (Real.rpow_pos_of_pos hc (1 - p)),
    ne_of_gt (Real.rpow_pos_of_pos hc (p * (1 - 2 * s))),
    ne_of_gt (Real.rpow_pos_of_pos hc (1 + 2 * s * (p - 1))),
    ne_of_gt (Real.rpow_pos_of_pos hk (1 - 2 * s))]

/-- Exact diagonal asymptotics below the first critical exponent. -/
theorem principal_diagonal_subcritical_asymptotic
    (p s : ℝ) (hp : 1 < p) (hs : 0 ≤ s) (hs2 : s < 1 / 2) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (1 + 2 * s * (p - 1)) *
      (principalDiagonalPolynomialCoeff p C *
        (harmonic (Nat.ceil ((C : ℝ) ^ p)) (2 * s) / harmonic C s ^ 2)))
      atTop (𝓝 ((1 - s) ^ 2 / (2 * (1 - 2 * s)))) := by
  have ha := polynomial_diagonal_pure_power_tendsto_half p hp
  have ha' : Tendsto (fun C : ℕ => principalDiagonalPolynomialCoeff p C /
      (C : ℝ) ^ (1 - p)) atTop (𝓝 (1 / 2)) := by
    simpa only [principalDiagonalPolynomialCoeff] using ha
  have hn := (principal_harmonic_subcritical_asymptotic (2 * s)
    (by linarith) (by linarith)).comp
      (principal_polynomial_cutoff_tendsto_atTop p (by linarith))
  have hd := principal_harmonic_subcritical_asymptotic s hs (by linarith)
  have hcont : ContinuousAt (fun x : ℝ => x ^ (1 - 2 * s)) 1 :=
    continuousAt_id.rpow continuousAt_const (Or.inl (by norm_num))
  have hr : Tendsto (fun C : ℕ =>
      ((Nat.ceil ((C : ℝ) ^ p) : ℝ) / (C : ℝ) ^ p) ^ (1 - 2 * s))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      hcont.tendsto.comp (polynomial_cutoff_ratio_tendsto_one p (by linarith))
  have hpos : 0 < 1 / (1 - s) := div_pos (by norm_num) (by linarith)
  have hm := (ha'.mul (hn.mul hr)).div (hd.pow 2) (ne_of_gt (sq_pos_of_pos hpos))
  have he : (1 / 2 : ℝ) * (1 / (1 - 2 * s) * 1) / (1 / (1 - s)) ^ 2 =
      (1 - s) ^ 2 / (2 * (1 - 2 * s)) := by
    have h1 : 1 - s ≠ 0 := by linarith
    have h2 : 1 - 2 * s ≠ 0 := by linarith
    field_simp [h1, h2]
  rw [he] at hm
  apply Filter.Tendsto.congr' _ hm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with C hC
  exact principal_diagonal_subcritical_normalization p s C hC

end
end NRRGProportionalCutoff
