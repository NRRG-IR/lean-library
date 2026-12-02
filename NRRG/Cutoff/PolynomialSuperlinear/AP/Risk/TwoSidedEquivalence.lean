import NRRG.Cutoff.PolynomialSuperlinear.AP.Risk.ReverseBoundednessTransfer

/-! Boundedness and finite-limit equivalence of the original normalized MSE
and the principal normalized NRRG second moment. -/
namespace NRRGProportionalCutoff
open Filter Topology
noncomputable section

/-- Forward boundedness transfer, using Young's inequality at parameter one. -/
theorem polynomial_finiteMSE_bounded_of_principal_bounded
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (M : ℝ)
    (hM : ∀ᶠ C : ℕ in atTop, polynomialBenchmarkNRRGSecondMoment p s C ≤ M) :
    ∀ᶠ C : ℕ in atTop,
      (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) ≤ 2 * M + 2 := by
  have hA := (polynomialNormalizedAPMoment_tendsto_zero p hp).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hM, hA, polynomial_benchmark_fixed_young_sandwich p hp s 1
      (by norm_num)] with C hm ha h
  have hh := h.2
  norm_num at hh
  rw [polynomialBenchmarkNRRGRisk_eq_finiteMSE] at hh
  have ha' : polynomialNormalizedAPMoment p C < 1 := ha
  linarith

/-- Eventual boundedness of either normalized objective is equivalent. -/
theorem polynomial_finiteMSE_bounded_iff_principal_bounded
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) :
    (∃ M : ℝ, ∀ᶠ C : ℕ in atTop,
      (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) ≤ M) ↔
    (∃ M : ℝ, ∀ᶠ C : ℕ in atTop, polynomialBenchmarkNRRGSecondMoment p s C ≤ M) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨2 * M + 2, polynomial_principal_bounded_of_finiteMSE_bounded p hp s M hM⟩
  · rintro ⟨M, hM⟩
    exact ⟨2 * M + 2, polynomial_finiteMSE_bounded_of_principal_bounded p hp s M hM⟩

/-- Additive asymptotic equivalence under a principal upper bound. -/
theorem polynomial_finiteMSE_sub_principal_tendsto_zero
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (M : ℝ)
    (hM : ∀ᶠ C : ℕ in atTop, polynomialBenchmarkNRRGSecondMoment p s C ≤ M) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
      finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) -
      polynomialBenchmarkNRRGSecondMoment p s C) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let e : ℝ := ε / (2 * (|M| + 1))
  have he : 0 < e := by dsimp [e]; positivity
  have heM : e * M ≤ ε / 2 := by
    have h := mul_le_mul_of_nonneg_left (le_abs_self M) (le_of_lt he)
    have heq : e * (|M| + 1) = ε / 2 := by
      dsimp [e]
      have hn : |M| + 1 ≠ 0 := by positivity
      field_simp [hn]
    linarith
  have hd : 0 < 1 + 1 / e := by positivity
  have htol : 0 < ε / (2 * (1 + 1 / e)) := by positivity
  have hA := (polynomialNormalizedAPMoment_tendsto_zero p hp).eventually (Iio_mem_nhds htol)
  filter_upwards [hM, hA, polynomial_benchmark_fixed_young_sandwich p hp s e he] with C hm ha h
  have ha' : polynomialNormalizedAPMoment p C < ε / (2 * (1 + 1 / e)) := ha
  have ha2 := (lt_div_iff₀ (show 0 < 2 * (1 + 1 / e) by positivity)).mp ha'
  have ha3 : (1 + 1 / e) * polynomialNormalizedAPMoment p C < ε / 2 := by nlinarith only [ha2]
  have hn := (mul_le_mul_of_nonneg_left hm (le_of_lt he)).trans heM
  have hnon := polynomialNormalizedAPMoment_nonneg p C
  have hlo := h.1
  have hhi := h.2
  rw [polynomialBenchmarkNRRGRisk_eq_finiteMSE] at hlo hhi
  rw [Real.dist_eq, sub_zero]
  apply abs_lt.mpr
  constructor <;> nlinarith only [hlo, hhi, hn, ha3, hnon]

/-- Additive equivalence also holds under an original MSE upper bound. -/
theorem polynomial_finiteMSE_sub_principal_tendsto_zero_of_risk_bounded
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (M : ℝ)
    (hM : ∀ᶠ C : ℕ in atTop,
      (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) ≤ M) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
      finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) -
      polynomialBenchmarkNRRGSecondMoment p s C) atTop (𝓝 0) :=
  polynomial_finiteMSE_sub_principal_tendsto_zero p hp s (2 * M + 2)
    (polynomial_principal_bounded_of_finiteMSE_bounded p hp s M hM)

/-- Every finite limiting coefficient transfers in both directions. -/
theorem polynomial_finiteMSE_tendsto_iff_principal
    (p : ℝ) (hp : 1 < p) (s : ℕ → ℝ) (L : ℝ) :
    Tendsto (fun C : ℕ => (C : ℝ) ^ (p - 1 / p) *
      finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C)) atTop (𝓝 L) ↔
    Tendsto (polynomialBenchmarkNRRGSecondMoment p s) atTop (𝓝 L) := by
  constructor
  · intro hR
    have hM : ∀ᶠ C : ℕ in atTop,
        (C : ℝ) ^ (p - 1 / p) * finiteMSE C (Nat.ceil ((C : ℝ) ^ p)) (s C) ≤ L + 1 := by
      filter_upwards [Metric.tendsto_nhds.1 hR 1 (by norm_num)] with C hC
      rw [Real.dist_eq] at hC
      have hh := (abs_lt.mp hC).2
      linarith
    have hd := polynomial_finiteMSE_sub_principal_tendsto_zero_of_risk_bounded p hp s (L + 1) hM
    have ht := hR.sub hd
    rw [sub_zero] at ht
    convert ht using 1
    funext C
    ring
  · exact polynomial_finiteMSE_tendsto_of_principal p hp s L

end
end NRRGProportionalCutoff
