import NRRG.Calibration.Feasible.Risk.RelativeRisk

/-! Collection I — Phase III.5F.3C.1: generalized Euler reflection. -/
namespace NRRGProportionalCutoff
open scoped BigOperators
noncomputable section

def feasibleEulerProduct (K : ℕ) (a b : ℝ) : ℝ :=
  ∑ i ∈ Finset.range K, harmonic (i + 1) a * ((i : ℝ) + 1) ^ (-b)

theorem feasibleEulerProduct_succ (K : ℕ) (a b : ℝ) :
    feasibleEulerProduct (K + 1) a b = feasibleEulerProduct K a b +
      harmonic (K + 1) a * ((K : ℝ) + 1) ^ (-b) := by
  unfold feasibleEulerProduct
  rw [Finset.sum_range_succ]

theorem feasibleEulerProduct_reflection (K : ℕ) (a b : ℝ) :
    feasibleEulerProduct K a b + feasibleEulerProduct K b a =
      harmonic K a * harmonic K b + harmonic K (a + b) := by
  induction K with
  | zero => simp [feasibleEulerProduct, harmonic]
  | succ K ih =>
    rw [feasibleEulerProduct_succ, feasibleEulerProduct_succ]
    simp only [feasibleEuler_harmonic_succ]
    have hp : 0 < (K : ℝ) + 1 := by positivity
    have h : ((K : ℝ) + 1) ^ (-(a + b)) =
        ((K : ℝ) + 1) ^ (-a) * ((K : ℝ) + 1) ^ (-b) := by
      rw [← Real.rpow_add hp]
      congr 1
      ring
    rw [h]
    calc
      _ = (feasibleEulerProduct K a b + feasibleEulerProduct K b a) +
          (harmonic K a + ((K : ℝ) + 1) ^ (-a)) * ((K : ℝ) + 1) ^ (-b) +
          (harmonic K b + ((K : ℝ) + 1) ^ (-b)) * ((K : ℝ) + 1) ^ (-a) := by ring
      _ = _ := by rw [ih]; ring

theorem feasibleEulerProduct_one_left (K : ℕ) (s : ℝ) :
    feasibleEulerProduct K 1 s = feasibleEulerSum K s := by
  rw [feasibleEulerSum_range]
  rfl

theorem feasibleEulerProduct_one_right (K : ℕ) (s : ℝ) :
    feasibleEulerProduct K s 1 =
      ∑ i ∈ Finset.range K, harmonic (i + 1) s / ((i : ℝ) + 1) := by
  unfold feasibleEulerProduct
  apply Finset.sum_congr rfl
  intro i _
  simp [Real.rpow_neg_one, div_eq_mul_inv]

theorem feasibleEulerSum_reflection (K : ℕ) (s : ℝ) :
    feasibleEulerSum K s + feasibleEulerProduct K s 1 =
      harmonic K 1 * harmonic K s + harmonic K (s + 1) := by
  have h := feasibleEulerProduct_reflection K 1 s
  rw [feasibleEulerProduct_one_left, add_comm (1 : ℝ) s] at h
  exact h

theorem feasibleCenteredAntagonistRisk_reflected (C : ℕ) (hC : 0 < C) (s : ℝ) :
    feasibleCenteredAntagonistRisk C s =
      (C : ℝ) * (harmonic C (2 * s) / harmonic C s ^ 2) -
        feasibleEulerProduct C s 1 / harmonic C s := by
  rw [feasibleCenteredAntagonistRisk_harmonic C hC]
  have hh : harmonic C s ≠ 0 := by
    rw [harmonic_eq_powerSum]
    exact ne_of_gt (powerSum_pos hC s)
  have h : feasibleEulerSum C s - harmonic C (s + 1) =
      harmonic C 1 * harmonic C s - feasibleEulerProduct C s 1 := by
    linarith only [feasibleEulerSum_reflection C s]
  rw [h, sub_div]
  have hc : harmonic C 1 * harmonic C s / harmonic C s = harmonic C 1 := by
    field_simp [hh]
  rw [hc]
  ring

end
end NRRGProportionalCutoff
