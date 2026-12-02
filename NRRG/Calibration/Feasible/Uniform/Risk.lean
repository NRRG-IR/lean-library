import NRRG.Calibration.Feasible.Uniform.Compensation

/-! Collection I — Phase III.5F.4B.3: locally uniform refined risk. -/
namespace NRRGProportionalCutoff
noncomputable section

-- A quantitative quotient estimate, with positive denominator bounds.
theorem feasibleUniformSquareQuotient_bound {x y X Y d M e : ℝ}
    (hd : 0 < d) (hM : 0 ≤ M) (he : 0 < e)
    (hx : d ≤ x) (hX : d ≤ X) (hxM : x ≤ M) (hXM : X ≤ M)
    (hY : |Y| ≤ M) (h1 : |x - X| < e) (h2 : |y - Y| < e) :
    |y/x^2 - Y/X^2| < e * (M^2 + 2*M^2) / d^4 := by
  have hx0 : 0 < x := lt_of_lt_of_le hd hx
  have hX0 : 0 < X := lt_of_lt_of_le hd hX
  have hM0 : 0 < M := lt_of_lt_of_le hx0 hxM
  have hden : 0 < x^2 * X^2 := mul_pos (sq_pos_of_pos hx0) (sq_pos_of_pos hX0)
  have hxs : d^2 ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x+d by linarith)]
  have hXs : d^2 ≤ X^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hX) (show 0 ≤ X+d by linarith)]
  have hD : d^4 ≤ x^2 * X^2 := by
    calc
      d^4 = d^2*d^2 := by ring
      _ ≤ _ := mul_le_mul hxs hXs (sq_nonneg d) (sq_nonneg x)
  have hXX : X^2 ≤ M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hXM) (show 0 ≤ M+X by linarith)]
  have hid : y/x^2 - Y/X^2 = ((y-Y)*X^2 + Y*(X-x)*(X+x))/(x^2*X^2) := by
    field_simp [hx0.ne', hX0.ne']
    ring
  rw [hid, abs_div, abs_of_pos hden]
  have hA : |(y-Y)*X^2| < e*M^2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg X)]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hX0))
        (mul_le_mul_of_nonneg_left hXX he.le)
  have hB : |Y*(X-x)*(X+x)| ≤ e*(2*M^2) := by
    rw [abs_mul, abs_mul, abs_of_pos (add_pos hX0 hx0), abs_sub_comm X x]
    have hprod : |Y| * |x-X| ≤ M*e := mul_le_mul hY h1.le (abs_nonneg _) hM
    calc
      _ ≤ (M*e)*(2*M) := mul_le_mul hprod (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hnum : |(y-Y)*X^2 + Y*(X-x)*(X+x)| < e*(M^2+2*M^2) := by
    linarith [abs_add_le ((y-Y)*X^2) (Y*(X-x)*(X+x))]
  exact lt_of_lt_of_le ((div_lt_div_iff_of_pos_right hden).2 hnum)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hD)

theorem feasibleScaledConcentration_uniform {a b : ℝ} (hb : b < 1 / 2) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℝ, a ≤ s → s ≤ b →
      |((n+1 : ℕ) : ℝ) * (harmonic (n+1) (2*s) / harmonic (n+1) s^2) -
        (1-s)^2/(1-2*s)| < e := by
  intro e he
  by_cases hab : a ≤ b
  · let d : ℝ := 1/(2*(1-a))
    let M : ℝ := 1 + 1/(1-b) + 1/(1-2*b)
    have ha0 : 0 < 1-a := by linarith
    have hb0 : 0 < 1-b := by linarith
    have hb2 : 0 < 1-2*b := by linarith
    have hd : 0 < d := by dsimp [d]; positivity
    have hM : 0 < M := by dsimp [M]; positivity
    let t : ℝ := min d (min 1 (e*d^4/(3*M^2)))
    have ht : 0 < t := by dsimp [t]; exact lt_min hd (lt_min (by norm_num) (by positivity))
    obtain ⟨N, hN⟩ := feasibleHarmonic_scaled_uniform (b := b) (by linarith) t ht
    obtain ⟨J, hJ⟩ := feasibleHarmonic_scaled_uniform (b := 2*b) (by linarith) t ht
    refine ⟨max N J, ?_⟩
    intro n hn s ha hs
    let x : ℝ := harmonic (n+1) s / ((n : ℝ)+1)^(1-s)
    let y : ℝ := harmonic (n+1) (2*s) / ((n : ℝ)+1)^(1-2*s)
    let X : ℝ := 1/(1-s)
    let Y : ℝ := 1/(1-2*s)
    have h1 : |x-X| < t := hN n (le_trans (le_max_left _ _) hn) s hs
    have h2 : |y-Y| < t := hJ n (le_trans (le_max_right _ _) hn) (2*s) (by linarith)
    have hs0 : 0 < 1-s := by linarith
    have hs2 : 0 < 1-2*s := by linarith
    have hXlo : 2*d ≤ X := by
      dsimp [d, X]
      have h : 1/(1-a) ≤ 1/(1-s) := one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith [show 2*(1/(2*(1-a))) = 1/(1-a) by
        rw [show (2*(1-a)) = 2*(1-a) by rfl];
        field_simp [show 1-a ≠ 0 by linarith]]
    have hXhi : X ≤ 1/(1-b) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have hYhi : |Y| ≤ M := by
      have hy : 0 < Y := by dsimp [Y]; positivity
      rw [abs_of_pos hy]
      have h : Y ≤ 1/(1-2*b) := one_div_le_one_div_of_le (by linarith) (by linarith)
      dsimp [M]
      linarith [show 0 < 1/(1-b) by positivity]
    have htd : t ≤ d := min_le_left _ _
    have ht1 : t ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hxt := abs_lt.mp h1
    have hx : d ≤ x := by linarith
    have hxM : x ≤ M := by dsimp [M]; linarith [show 0 < 1/(1-2*b) by positivity]
    have hXM : X ≤ M := by
      dsimp [M]
      linarith [show 0 < 1/(1-2*b) by positivity]
    have hq := feasibleUniformSquareQuotient_bound hd hM.le ht hx
        (by linarith : d ≤ X) hxM hXM hYhi h1 h2
    have htE : t ≤ e*d^4/(3*M^2) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hE : t*(M^2+2*M^2)/d^4 ≤ e := by
      apply (div_le_iff₀ (by positivity : 0 < d^4)).2
      have hh := (le_div_iff₀ (by positivity : 0 < 3*M^2)).1 htE
      linarith only [hh, show t*(M^2+2*M^2) = t*(3*M^2) by ring]
    have hp : 0 < (n : ℝ)+1 := by positivity
    have hh : harmonic (n+1) s ≠ 0 := by
      rw [harmonic_eq_powerSum]
      exact ne_of_gt (powerSum_pos (by omega) s)
    have hpow : (((n : ℝ)+1)^(1-s))^2 = ((n : ℝ)+1)^(1-2*s)*((n : ℝ)+1) := by
      calc
        _ = ((n : ℝ)+1)^((1-s)+(1-s)) := by rw [pow_two, Real.rpow_add hp]
        _ = ((n : ℝ)+1)^((1-2*s)+1) := by rw [show (1-s)+(1-s) = (1-2*s)+1 by ring]
        _ = _ := by rw [Real.rpow_add hp, Real.rpow_one]
    have hxy : y/x^2 = ((n+1 : ℕ) : ℝ)*(harmonic (n+1) (2*s)/harmonic (n+1) s^2) := by
      dsimp [x,y]
      push_cast
      field_simp [hh, ne_of_gt (Real.rpow_pos_of_pos hp (1-s)),
          ne_of_gt (Real.rpow_pos_of_pos hp (1-2*s))]
      rw [hpow]
      ring
    have hXY : Y/X^2 = (1-s)^2/(1-2*s) := by
      dsimp [X,Y]
      field_simp [show 1-s ≠ 0 by linarith, show 1-2*s ≠ 0 by linarith]
    rw [← hxy, ← hXY]
    exact lt_of_lt_of_le hq hE
  · exact ⟨0, fun n hn s ha hs => False.elim (hab (le_trans ha hs))⟩

theorem feasibleCenteredAntagonistRisk_uniform {a b : ℝ} (hb : b < 1 / 2) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ C ≥ N, ∀ s : ℝ, a ≤ s → s ≤ b →
      |feasibleCenteredAntagonistRisk C s - feasibleRefinedRisk s| < e := by
  intro e he
  obtain ⟨N,hN⟩ := feasibleScaledConcentration_uniform (a := a) hb (e/2) (by linarith)
  obtain ⟨J,hJ⟩ := feasibleHarmonicCompensation_uniform (a := a) (b := b) (by linarith) (e/2)
      (by linarith)
  refine ⟨max (N+1) J, ?_⟩
  intro C hC s ha hs
  have hc : 0 < C := by omega
  have hj : J ≤ C := le_trans (le_max_right _ _) hC
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : C ≠ 0)
  have h1 := hN n (by omega) s ha hs
  have h2 := hJ (n+1) hj s ha hs
  rw [feasibleCenteredAntagonistRisk_reflected _ hc, feasibleRefinedRisk]
  rw [show ((↑(n+1) : ℝ) * (harmonic (n+1) (2*s)/harmonic (n+1) s^2) -
      feasibleEulerProduct (n+1) s 1 / harmonic (n+1) s) - ((1-s)^2/(1-2*s)-1/(1-s)) =
    ((↑(n+1) : ℝ)*(harmonic (n+1) (2*s)/harmonic (n+1) s^2)-(1-s)^2/(1-2*s)) -
        (feasibleEulerProduct (n+1) s 1 / harmonic (n+1) s-1/(1-s)) by ring]
  exact lt_of_le_of_lt (abs_sub _ _) (by linarith)

end
end NRRGProportionalCutoff
