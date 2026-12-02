module

public import Mathlib

/-!
# NRRG Chain: Shared Foundational Core

Certified shared definitions and theorems extracted from
the historical foundational developments of NRRG Theory.

Historical declaration identities are retained separately
in the architectural preservation registry.
-/

@[expose] public section

open scoped BigOperators

namespace NRRGChain

noncomputable section

def hitOrder {m : ℕ} (i : Fin m) : ℝ :=
  (i.val : ℝ) + 1

def reciprocalRank {m : ℕ} (r : Fin m → ℕ) (i : Fin m) : ℝ :=
  1 / (r i : ℝ)

def precisionAtHit {m : ℕ} (r : Fin m → ℕ) (i : Fin m) : ℝ :=
  hitOrder i / (r i : ℝ)

-- For positive j, powerLawWeight j b = j^(-b).
def powerLawWeight (j b : ℝ) : ℝ :=
  Real.exp (-b * Real.log j)

def idealReciprocalRankGain (D : ℕ) : ℝ :=
  ∑ i : Fin D, 1 / hitOrder i

def degreeOneNormalizedRankGain {m : ℕ} (r : Fin m → ℕ) (D : ℕ) : ℝ :=
  (∑ i : Fin m, reciprocalRank r i) / idealReciprocalRankGain D

def averagePrecisionAt {m : ℕ} (r : Fin m → ℕ) (C : ℕ) : ℝ :=
  (∑ i : Fin m, precisionAtHit r i) / C

lemma hitOrder_pos {m : ℕ} (i : Fin m) : 0 < hitOrder i := by
  unfold hitOrder
  positivity

lemma idealReciprocalRankGain_pos {D : ℕ} (hD : 0 < D) :
    0 < idealReciprocalRankGain D := by
  unfold idealReciprocalRankGain
  exact Finset.sum_pos
    (fun i _ => one_div_pos.mpr (hitOrder_pos i))
    ⟨⟨0, hD⟩, Finset.mem_univ _⟩

end

end NRRGChain
