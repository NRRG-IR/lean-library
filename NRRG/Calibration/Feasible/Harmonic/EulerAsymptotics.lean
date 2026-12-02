import NRRG.Calibration.Feasible.Core.WeightedMean

/-! Collection I — Phase III.5F.3C.2B: generalized Euler product asymptotics. -/
namespace NRRGProportionalCutoff
open Filter
open scoped BigOperators Topology
noncomputable section

theorem feasibleEulerProduct_ratio_of_scaled (a b : ℝ) (hab : a + b < 2)
    (ha : Tendsto (fun i : ℕ => harmonic (i + 1) a /
      ((i : ℝ) + 1) ^ (1 - a)) atTop (𝓝 (1 / (1 - a)))) :
    Tendsto (fun C : ℕ => feasibleEulerProduct C a b /
      harmonic C (a + b - 1)) atTop (𝓝 (1 / (1 - a))) := by
  let w : ℕ → ℝ := fun i => ((i : ℝ) + 1) ^ (-(a + b - 1))
  let f : ℕ → ℝ := fun i => harmonic (i + 1) a / ((i : ℝ) + 1) ^ (1 - a)
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    dsimp [w]
    positivity
  have hW : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, w i) atTop atTop := by
    change Tendsto (fun n : ℕ => powerSum n (a + b - 1)) atTop atTop
    exact powerSum_tendsto_atTop_of_le_one (by linarith)
  have h := feasibleWeightedMean_tendsto w f (1 / (1 - a)) hw hW ha
  have hterm (i : ℕ) : w i * f i =
      harmonic (i + 1) a * ((i : ℝ) + 1) ^ (-b) := by
    dsimp [w, f]
    have hp : 0 < (i : ℝ) + 1 := by positivity
    rw [div_eq_mul_inv, ← Real.rpow_neg hp.le]
    calc
      _ = harmonic (i + 1) a *
          (((i : ℝ) + 1) ^ (-(a + b - 1)) *
            ((i : ℝ) + 1) ^ (-(1 - a))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hp]
        rw [show -(a + b - 1) + -(1 - a) = -b by ring]
  have heq (n : ℕ) : (∑ i ∈ Finset.range n, w i * f i) =
      feasibleEulerProduct n a b := by
    unfold feasibleEulerProduct
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  have hden (n : ℕ) : (∑ i ∈ Finset.range n, w i) = harmonic n (a + b - 1) := by
    rw [harmonic_eq_powerSum]
    rfl
  simpa only [heq, hden] using h

theorem feasibleHarmonic_scaled_succ_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (fun i : ℕ => harmonic (i + 1) a /
      ((i : ℝ) + 1) ^ (1 - a)) atTop (𝓝 (1 / (1 - a))) := by
  have hbase : Tendsto (fun i : ℕ => harmonic i a /
      ((i : ℝ) + 1) ^ (1 - a)) atTop (𝓝 (1 / (1 - a))) := by
    simpa only [harmonic_eq_powerSum, powerSum, partialPower] using
      (partialPower_scaled_limit ha0 ha1)
  have hcast : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  have h := hbase.add hinv
  simp only [add_zero] at h
  have heq (i : ℕ) : harmonic (i + 1) a / ((i : ℝ) + 1) ^ (1 - a) =
      harmonic i a / ((i : ℝ) + 1) ^ (1 - a) + 1 / ((i : ℝ) + 1) := by
    rw [feasibleEuler_harmonic_succ, add_div]
    have hp : 0 < (i : ℝ) + 1 := by positivity
    congr 1
    rw [div_eq_mul_inv, ← Real.rpow_neg hp.le, ← Real.rpow_add hp]
    rw [show -a + -(1 - a) = (-1 : ℝ) by ring, Real.rpow_neg_one, one_div]
  simpa only [heq] using h

theorem feasibleEulerProduct_ratio_nonneg {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hab : a + b < 2) :
    Tendsto (fun C : ℕ => feasibleEulerProduct C a b /
      harmonic C (a + b - 1)) atTop (𝓝 (1 / (1 - a))) :=
  feasibleEulerProduct_ratio_of_scaled a b hab (feasibleHarmonic_scaled_succ_nonneg ha0 ha1)

theorem feasibleHarmonicCompensation_tendsto_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun C : ℕ => feasibleEulerProduct C s 1 / harmonic C s)
      atTop (𝓝 (1 / (1 - s))) := by
  simpa only [add_sub_cancel_right] using
    (feasibleEulerProduct_ratio_nonneg (b := 1) hs0 hs1 (by linarith))

end
end NRRGProportionalCutoff
