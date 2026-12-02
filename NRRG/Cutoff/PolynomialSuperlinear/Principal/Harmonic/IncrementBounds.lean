import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.GrowthBounds

/-!
# Harmonic cutoff increment bounds

For nonnegative reciprocal-rank exponents, harmonic mass is nondecreasing
and its increment between any two cutoffs is at most the number of added
ranks. These finite bounds prepare the comparison of nearby cutoffs in
subsequent asymptotic arguments.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- One-step harmonic growth is between zero and one when `s ≥ 0`. -/
theorem principal_harmonic_succ_increment_bounds (K : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    0 ≤ harmonic (K + 1) s - harmonic K s ∧
      harmonic (K + 1) s - harmonic K s ≤ 1 := by
  rw [principal_harmonic_succ]
  have hnonneg : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ (-s) :=
    Real.rpow_nonneg (by positivity) _
  have hle : ((K + 1 : ℕ) : ℝ) ^ (-s) ≤ 1 := by
    simpa only [rank, Fin.val_last, Nat.cast_add, Nat.cast_one]
      using (principal_rank_weight_le_one (Fin.last K) hs)
  constructor <;> linarith

/-- Between arbitrary ordered cutoffs, the harmonic increment is at most
    the number of additional ranks (for nonnegative exponents). -/
theorem principal_harmonic_cutoff_increment_bounds {K L : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hKL : K ≤ L) :
    0 ≤ harmonic L s - harmonic K s ∧
      harmonic L s - harmonic K s ≤ (L - K : ℕ) := by
  have hstep : ∀ n : ℕ,
      harmonic (K + n) s - harmonic K s ≤ (n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hb := (principal_harmonic_succ_increment_bounds (K + n) hs).2
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [Nat.add_succ] at hb
      rw [Nat.add_succ, hcast]
      linarith
  have hmono : harmonic K s ≤ harmonic L s :=
    principal_harmonic_mono_cutoff s hKL
  have heq : K + (L - K) = L := Nat.add_sub_of_le hKL
  constructor
  · linarith
  · simpa only [heq] using hstep (L - K)

end
end NRRGProportionalCutoff
