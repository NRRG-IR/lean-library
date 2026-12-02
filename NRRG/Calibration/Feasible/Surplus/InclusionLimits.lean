import NRRG.Calibration.Feasible.Surplus.UniformCompensation

/-! Collection I — Phase III.5F.4D.3C: fixed-surplus inclusion limits. -/
namespace NRRGProportionalCutoff
open Filter
open scoped Topology BigOperators
noncomputable section

/-- Fixed-order binomial ratios are asymptotically invariant under fixed surplus. -/
theorem feasibleSurplusChooseRatio_tendsto (d j : ℕ) :
    Tendsto (fun C : ℕ => (Nat.choose C j : ℝ) / Nat.choose (C+d) j)
      atTop (𝓝 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : Tendsto (fun C : ℕ => C-1) atTop atTop := by
      apply tendsto_atTop.2
      intro n
      filter_upwards [eventually_ge_atTop (n+1)] with C hC
      omega
    have h := (fixedSurplusInverseRatio_tendsto d).mul (ih.comp hp)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (j+1)] with C hC
    have he : C-1+1 = C := by omega
    have hf : (C-1+d)+1 = C+d := by omega
    have ha := feasibleChoose_adjacent (C-1) j
    have hb := feasibleChoose_adjacent (C-1+d) j
    rw [he] at ha
    rw [hf] at hb
    have ha' : ((j : ℝ)+1) * (Nat.choose C (j+1) : ℝ) =
        (C : ℝ) * Nat.choose (C-1) j := by exact_mod_cast ha
    have hb' : ((j : ℝ)+1) * (Nat.choose (C+d) (j+1) : ℝ) =
        ((C+d : ℕ) : ℝ) * Nat.choose (C-1+d) j := by exact_mod_cast hb
    have hl : (Nat.choose (C-1+d) j : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : j ≤ C-1+d)))
    have hm : ((C+d : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : C+d ≠ 0)
    have hj : (j : ℝ)+1 ≠ 0 := by positivity
    change (C : ℝ)/((C+d : ℕ) : ℝ) *
      ((Nat.choose (C-1) j : ℝ)/Nat.choose (C-1+d) j) = _
    rw [show (Nat.choose C (j+1) : ℝ) =
      (C : ℝ)*Nat.choose (C-1) j/((j : ℝ)+1) by
        apply (eq_div_iff hj).2
        linarith only [ha']]
    rw [show (Nat.choose (C+d) (j+1) : ℝ) =
      ((C+d : ℕ) : ℝ)*Nat.choose (C-1+d) j/((j : ℝ)+1) by
        apply (eq_div_iff hj).2
        linarith only [hb']]
    field_simp [hm, hl, hj]

/-- All fixed inclusion orders have their equal-capacity limiting values. -/
theorem feasibleSurplusInclusion_tendsto (d j : ℕ) :
    Tendsto (fun C : ℕ => feasibleInclusion C (C+d) j)
      atTop (𝓝 (1/((j : ℝ)+1))) := by
  have h := (feasibleSurplusChooseRatio_tendsto d j).div_const ((j : ℝ)+1)
  apply h.congr'
  exact Eventually.of_forall fun C => by
    change (Nat.choose C j : ℝ) / Nat.choose (C+d) j / ((j : ℝ)+1) =
      feasibleInclusion C (C+d) j
    rw [feasibleInclusion_supercapacity C (C+d) j (by omega)]
    rw [div_div, mul_comm ((Nat.choose (C+d) j : ℝ))]

theorem feasibleSurplusInclusion_one (d : ℕ) :
    Tendsto (fun C : ℕ => feasibleInclusion C (C+d) 1) atTop (𝓝 (1/2 : ℝ)) := by
  have h := feasibleSurplusInclusion_tendsto d 1
  norm_num at h
  exact h

theorem feasibleSurplusInclusion_two (d : ℕ) :
    Tendsto (fun C : ℕ => feasibleInclusion C (C+d) 2) atTop (𝓝 (1/3 : ℝ)) := by
  have h := feasibleSurplusInclusion_tendsto d 2
  norm_num at h
  exact h

theorem feasibleSurplusInclusion_three (d : ℕ) :
    Tendsto (fun C : ℕ => feasibleInclusion C (C+d) 3) atTop (𝓝 (1/4 : ℝ)) := by
  have h := feasibleSurplusInclusion_tendsto d 3
  norm_num at h
  exact h

theorem feasibleSurplusConcentrationCoefficient_tendsto (d : ℕ) :
    Tendsto (fun C : ℕ => 6*(feasibleInclusion C (C+d) 1 -
      feasibleInclusion C (C+d) 2)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (6 : ℝ))).mul ((feasibleSurplusInclusion_one d).sub
    (feasibleSurplusInclusion_two d))
  norm_num at h
  exact h

theorem feasibleSurplusCompensationCoefficient_tendsto (d : ℕ) :
    Tendsto (fun C : ℕ => 12*feasibleAPHarmonicCoefficient C (C+d)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (12 : ℝ))).mul
    ((feasibleSurplusInclusion_two d).sub (feasibleSurplusInclusion_three d))
  norm_num at h
  simpa [feasibleAPHarmonicCoefficient] using h

theorem feasibleSurplusReciprocalCoefficient_tendsto (d : ℕ) :
    Tendsto (fun C : ℕ => feasibleReflectedAPReciprocal C (C+d)) atTop (𝓝 0) := by
  have h1 := feasibleSurplusInclusion_one d
  have h2 := feasibleSurplusInclusion_two d
  have h3 := feasibleSurplusInclusion_three d
  have h := ((h1.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul h2)).add h3).sub (h2.sub h3)
  norm_num at h
  simpa [feasibleReflectedAPReciprocal, feasibleAPReciprocalCoefficient,
    feasibleAPHarmonicCoefficient] using h

end
end NRRGProportionalCutoff
