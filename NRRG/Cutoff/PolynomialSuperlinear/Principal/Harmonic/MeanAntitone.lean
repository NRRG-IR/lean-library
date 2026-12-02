import NRRG.Cutoff.PolynomialSuperlinear.Principal.Harmonic.MeanDecay

/-!
# Global antitonicity of normalized harmonic mass

The one-step mean-decay inequality extends to every pair of positive cutoffs.
This establishes a global comparison of harmonic averages, without assuming
that the larger cutoff is dyadic or a multiple of the smaller cutoff.
-/

namespace NRRGProportionalCutoff

noncomputable section

/-- For positive cutoffs `K ≤ L`, the mean harmonic weight at `L`
    does not exceed the mean harmonic weight at `K`. -/
theorem principal_harmonic_mean_antitone
    (K L : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (hK : 0 < K) (hKL : K ≤ L) :
    harmonic L s / (L : ℝ) ≤ harmonic K s / (K : ℝ) := by
  induction L, hKL using Nat.le_induction with
  | base =>
      exact le_refl _
  | succ L hKL ih =>
      exact (principal_harmonic_mean_succ L hs (lt_of_lt_of_le hK hKL)).trans ih

/-- The normalized harmonic means form an antitone sequence on
    strictly positive natural cutoffs. -/
theorem principal_harmonic_mean_antitone_on_positive {s : ℝ}
    (hs : 0 ≤ s) :
    AntitoneOn (fun K : ℕ => harmonic K s / (K : ℝ))
      (Set.Ici 1) := by
  intro K hK L hL hKL
  exact principal_harmonic_mean_antitone K L hs
    (by
      have hK_one : 1 ≤ K := by simpa only [Set.mem_Ici] using hK
      omega) hKL

end
end NRRGProportionalCutoff
