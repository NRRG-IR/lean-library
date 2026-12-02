import NRRG.Calibration.Feasible.FixedDeficit.Summation

/-! Collection I — Phase III.4C.3: harmonic normalization. -/
open Filter
open scoped Topology BigOperators
namespace NRRGProportionalCutoff
noncomputable section

/-- Exact reversal of the finite terminal profile, extended by zero. -/
theorem fixedDeficitNormalization_eq_tsum {C : ℕ} (hC : 0 < C)
    {p : ℝ} (hp : 0 < p) (d : ℕ) :
    harmonic (C - d) (-p) / (C : ℝ) ^ p =
      ∑' j : ℕ, ((↑(C - (j + d)) : ℝ) / (C : ℝ)) ^ p := by
  let N := C - d
  let f : ℕ → ℝ := fun j => ((↑(C - (j + d)) : ℝ) / (C : ℝ)) ^ p
  have hz : ∀ j : ℕ, j ∉ Finset.range N → f j = 0 := by
    intro j hj
    have hj' : N ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
    have hzero : C - (j + d) = 0 := by dsimp [N] at hj'; omega
    simp [f, hzero, Real.zero_rpow hp.ne']
  have ht : (∑' j : ℕ, f j) = ∑ j ∈ Finset.range N, f j :=
    tsum_eq_sum hz
  change harmonic N (-p) / (C : ℝ) ^ p = ∑' j : ℕ, f j
  rw [ht, harmonic_eq_powerSum, powerSum, Finset.sum_div]
  simp only [neg_neg]
  rw [← Finset.sum_range_reflect f N]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hidx : C - ((N - 1 - i) + d) = i + 1 := by
    dsimp [N] at hi' ⊢
    omega
  dsimp [f]
  rw [hidx, Nat.cast_add, Nat.cast_one]
  rw [Real.div_rpow (by positivity : 0 ≤ (i : ℝ) + 1) (by positivity : 0 ≤ (C : ℝ))]

/-- Shifted harmonic normalization converges to the geometric tail. -/
theorem fixedDeficitNormalization_tendsto {p : ℕ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau))
    (d : ℕ) :
    Tendsto (fun C : ℕ => harmonic (C - d) (-p C) / (C : ℝ) ^ p C)
      atTop (𝓝 (Real.exp (-((d : ℝ) * tau)) * (1 - Real.exp (-tau))⁻¹)) := by
  apply (fixedDeficitShiftedSum_tendsto htau hr d).congr'
  filter_upwards [fixedDeficitPower_eventually_ge_one htau hr,
    eventually_ge_atTop (1 : ℕ)] with C hp hc
  exact (fixedDeficitNormalization_eq_tsum (show 0 < C by omega)
    (show 0 < p C by linarith) d).symm

/-- Full harmonic normalization converges to the geometric partition sum. -/
theorem fixedDeficitFullNormalization_tendsto {p : ℕ → ℝ} {tau : ℝ}
    (htau : 0 < tau)
    (hr : Tendsto (fun C : ℕ => p C / (C : ℝ)) atTop (𝓝 tau)) :
    Tendsto (fun C : ℕ => harmonic C (-p C) / (C : ℝ) ^ p C)
      atTop (𝓝 (1 - Real.exp (-tau))⁻¹) := by
  simpa only [Nat.sub_zero, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]
    using fixedDeficitNormalization_tendsto htau hr 0

end
end NRRGProportionalCutoff
