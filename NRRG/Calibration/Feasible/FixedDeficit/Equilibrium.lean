import NRRG.Calibration.Feasible.FixedDeficit.Risk

/-! Collection I — Phase III.4E.1: algebraic equilibrium foundations. -/
namespace NRRGProportionalCutoff
noncomputable section

/-- Risk in the geometric ratio coordinate. -/
def fixedDeficitRatioRisk (d : ℕ) (t : ℝ) : ℝ :=
  1 / 5 - t ^ d / 2 + t ^ (2 * d) * (3 + t) / (6 * (1 + t))

/-- The equilibrium balance, scaled by three. -/
def fixedDeficitBalance (d : ℕ) (t : ℝ) : ℝ :=
  t ^ (d - 1) * ((d : ℝ) * t + 2 * (d : ℝ) * (t / (1 + t)) -
    (t / (1 + t)) ^ 2)

/-- Exact transformation of the exponential risk. -/
theorem fixedDeficitRisk_eq_ratioRisk (d : ℕ) (tau : ℝ) :
    feasibleFixedDeficitRisk d tau = fixedDeficitRatioRisk d (Real.exp (-tau)) := by
  have he : Real.exp (-((d : ℝ) * tau)) = Real.exp (-tau) ^ d :=
    fixedDeficitExp_eq_pow tau d
  have he2 : Real.exp (-((d : ℝ) * (2 * tau))) = Real.exp (-tau) ^ (2 * d) := by
    rw [← Real.exp_natCast_mul]
    push_cast
    congr 1
    ring
  have hn : 1 + Real.exp (-tau) ≠ 0 := by positivity
  unfold feasibleFixedDeficitRisk fixedDeficitRatioRisk
  rw [he, he2, show 2 * d = d + d by omega, pow_add]
  field_simp [hn]; ring

/-- The balance at the left endpoint. -/
theorem fixedDeficitBalance_zero (d : ℕ) : fixedDeficitBalance d 0 = 0 := by
  simp [fixedDeficitBalance]

/-- The balance at the right endpoint. -/
theorem fixedDeficitBalance_one (d : ℕ) :
    fixedDeficitBalance d 1 = 2 * (d : ℝ) - 1 / 4 := by
  unfold fixedDeficitBalance
  norm_num
  ring

/-- The right endpoint is strictly above the equilibrium threshold. -/
theorem fixedDeficitBalance_one_gt {d : ℕ} (hd : 1 ≤ d) :
    3 * (d : ℝ) / 2 < fixedDeficitBalance d 1 := by
  rw [fixedDeficitBalance_one]
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- The fractional coordinate is strictly increasing on nonnegative ratios. -/
theorem fixedDeficitFraction_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    x / (1 + x) < y / (1 + y) := by
  have hy : 0 ≤ y := hx.trans hxy.le
  apply (div_lt_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)).2
  nlinarith

/-- The inner balance is nonnegative and strictly increasing. -/
theorem fixedDeficitBalance_strictMonoOn {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (fixedDeficitBalance d) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx.1
  have hy0 : 0 ≤ y := hy.1
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let u : ℝ := x / (1 + x)
  let v : ℝ := y / (1 + y)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hu1 : u < 1 := (div_lt_one (by linarith : 0 < 1 + x)).2 (by linarith)
  have hv1 : v < 1 := (div_lt_one (by linarith : 0 < 1 + y)).2 (by linarith)
  have huv : u < v := fixedDeficitFraction_lt hx0 hxy
  let a : ℝ := (d : ℝ) * x + 2 * (d : ℝ) * u - u ^ 2
  let b : ℝ := (d : ℝ) * y + 2 * (d : ℝ) * v - v ^ 2
  have ha : 0 ≤ a := by
    have h := mul_nonneg hu (show 0 ≤ 2 * (d : ℝ) - u by linarith)
    have h' := mul_nonneg (show 0 ≤ (d : ℝ) by linarith) hx0
    dsimp [a]
    nlinarith only [h, h']
  have hab : a < b := by
    have h := mul_pos (sub_pos.mpr huv) (show 0 < 2 * (d : ℝ) - u - v by linarith)
    have h' := mul_pos (show 0 < (d : ℝ) by linarith) (sub_pos.mpr hxy)
    dsimp [a, b]
    nlinarith only [h, h']
  have hp : x ^ (d - 1) ≤ y ^ (d - 1) := pow_le_pow_left₀ hx0 hxy.le _
  have hypos : 0 < y := lt_of_le_of_lt hx0 hxy
  change x ^ (d - 1) * a < y ^ (d - 1) * b
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp ha)
    (mul_lt_mul_of_pos_left hab (pow_pos hypos _))

end
end NRRGProportionalCutoff
