module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Subcritical harmonic asymptotics

Power-sum bounds and normalization limits in the subcritical and critical regimes.

Part of NRRG Theory, Collection I.
-/

public section

open Filter
open scoped BigOperators Topology

namespace NRRGProportionalCutoff

noncomputable section
@[expose] def partialPower (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ (-s)

theorem partialPower_one (n : ℕ) : partialPower n 1 = (_root_.harmonic n : ℝ) := by
  unfold partialPower _root_.harmonic
  push_cast
  simp [Real.rpow_neg_one]

theorem partialPower_one_div_log :
    Tendsto (fun n : ℕ => partialPower n 1 / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := Real.tendsto_harmonic_sub_log.div_atTop hlog
  have h := hsmall.add (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnz := (Real.log_pos hn').ne'
  rw [partialPower_one]
  simp only [Function.comp_apply]
  field_simp [hnz]
  ring

theorem partialPower_bounds (n : ℕ) {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s < 1) :
    (((n : ℝ) + 1) ^ (1 - s) - 1) / (1 - s) ≤ partialPower n s ∧
      partialPower (n + 1) s ≤ 1 + (((n : ℝ) + 1) ^ (1 - s) - 1) / (1 - s) := by
  have ha : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc 1 (1 + (n : ℝ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (neg_nonpos.mpr h₀)
  have hi : (∫ x in (1 : ℝ)..1 + (n : ℝ), x ^ (-s)) =
      (((n : ℝ) + 1) ^ (1 - s) - 1) / (1 - s) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < -s)), Real.one_rpow]
    simp only [sub_eq_add_neg, add_comm]
  constructor
  · rw [← hi]
    simpa [partialPower, add_comm] using AntitoneOn.integral_le_sum ha
  · rw [← hi]
    unfold partialPower
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_add, Real.one_rpow, add_comm 1]
    gcongr
    simpa [Nat.cast_add, Nat.cast_one, add_comm, add_left_comm] using
      AntitoneOn.sum_le_integral ha

theorem partialPower_scaled_limit {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s < 1) :
    Tendsto (fun n : ℕ => partialPower n s / ((n : ℝ) + 1) ^ (1 - s))
      atTop (𝓝 (1 / (1 - s))) := by
  have hp : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 - s)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h₁)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have he : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ (1 - s))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hp
  have hl : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1) ^ (1 - s)) / (1 - s))
      atTop (𝓝 (1 / (1 - s))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub he).div_const (1 - s)
  have hu := he.add hl
  simp only [zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards with n
    have hpos : 0 < ((n : ℝ) + 1) ^ (1 - s) := Real.rpow_pos_of_pos (by positivity) _
    have hbound := (partialPower_bounds n h₀ h₁).1
    have h := div_le_div_of_nonneg_right hbound hpos.le
    convert h using 1
    field_simp [hpos.ne', (sub_pos.mpr h₁).ne']
  · filter_upwards with n
    have hpos : 0 < ((n : ℝ) + 1) ^ (1 - s) := Real.rpow_pos_of_pos (by positivity) _
    have hstep : partialPower n s ≤ partialPower (n + 1) s := by
      unfold partialPower
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
    have h := div_le_div_of_nonneg_right (hstep.trans (partialPower_bounds n h₀ h₁).2) hpos.le
    convert h using 1
    field_simp [hpos.ne', (sub_pos.mpr h₁).ne']

/-- Below one the normalization ratio is a power of the cutoff ratio. -/
theorem partialPower_ratio_below_one {s κ : ℝ} (h₀ : 0 ≤ s) (h₁ : s < 1)
    (hκ : 0 < κ) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (hr : Tendsto (fun n : ℕ => ((K n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 κ)) :
    Tendsto (fun n => partialPower (K n) s / partialPower n s)
      atTop (𝓝 (κ ^ (1 - s))) := by
  have h := partialPower_scaled_limit h₀ h₁
  have hz : (1 : ℝ) / (1 - s) ≠ 0 := one_div_ne_zero (sub_pos.mpr h₁).ne'
  have hn := (h.comp hK).div h hz
  rw [div_self hz] at hn
  have hp := hr.rpow_const (p := 1 - s) (Or.inl hκ.ne')
  have hh := hn.mul hp
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn'
  simp only [Function.comp_apply, Pi.div_apply]
  have hA : 0 < (K n : ℝ) + 1 := by positivity
  have hB : 0 < (n : ℝ) + 1 := by positivity
  rw [Real.div_rpow hA.le hB.le]
  field_simp [(Real.rpow_pos_of_pos hA (1 - s)).ne',
    (Real.rpow_pos_of_pos hB (1 - s)).ne']

theorem partialPower_ratio_at_one {K : ℕ → ℕ} {κ : ℝ}
    (hK : Tendsto K atTop atTop)
    (hr : Tendsto (fun n => (K n : ℝ) / (n : ℝ)) atTop (𝓝 κ))
    (hκ : 0 < κ) :
    Tendsto (fun n => partialPower (K n) 1 / partialPower n 1) atTop (𝓝 1) := by
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff := (Real.tendsto_harmonic_sub_log.comp hK).sub Real.tendsto_harmonic_sub_log
  have hlog := (Real.continuousAt_log hκ.ne').tendsto.comp hr
  have hb := (hdiff.add hlog).div_atTop hl
  have hzero : Tendsto (fun n => (partialPower (K n) 1 - partialPower n 1) /
      Real.log (n : ℝ)) atTop (𝓝 0) := by
    have he : Tendsto (fun n => (((_root_.harmonic (K n) : ℝ) - Real.log (K n) -
        ((_root_.harmonic n : ℝ) - Real.log n)) + Real.log ((K n : ℝ) / (n : ℝ))) /
        Real.log (n : ℝ)) atTop (𝓝 0) := hb
    apply he.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ), hK.eventually (eventually_ge_atTop (1 : ℕ))]
      with n hn hk
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hk' : (K n : ℝ) ≠ 0 := by exact_mod_cast (show K n ≠ 0 by omega)
    rw [partialPower_one, partialPower_one, Real.log_div hk' hn']
    congr 1
    ring
  have ht := (hzero.div partialPower_one_div_log one_ne_zero).add
    (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [zero_div, zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hh : partialPower n 1 ≠ 0 := by
    rw [partialPower_one]
    exact (lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega)))
      (log_add_one_le_harmonic n)).ne'
  simp only [Pi.div_apply]
  field_simp [(Real.log_pos hn').ne', hh]
  ring

end
end NRRGProportionalCutoff
