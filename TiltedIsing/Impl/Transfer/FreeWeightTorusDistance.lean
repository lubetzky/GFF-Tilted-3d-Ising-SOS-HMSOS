-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.FreeWeightGlobalBound
import Mathlib.Tactic

/-! # The distance to the free zeros on the momentum torus -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG

/-- Euclidean distance to the two zero classes modulo `(2πℤ)²`, obtained by taking the
infimum over all period translates of the argument. This defines the source torus distance
in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`] on every real representative, without selecting a fundamental domain. -/
noncomputable def freeTorusZeroDistance (ρ : OpenDensitySimplex) (k : ℝ × ℝ) : ℝ :=
  ⨅ z : ℤ × ℤ, freeZeroDistance ρ
    (k + (2 * Real.pi * (z.1 : ℝ), 2 * Real.pi * (z.2 : ℝ)))

theorem freeTorusZeroDistance_nonneg (ρ : OpenDensitySimplex) (k : ℝ × ℝ) :
    0 ≤ freeTorusZeroDistance ρ k := by
  exact le_ciInf fun z => freeZeroDistance_nonneg ρ _

/-- Choosing the zero translate bounds torus distance by the Euclidean representative distance. -/
theorem freeTorusZeroDistance_le (ρ : OpenDensitySimplex) (k : ℝ × ℝ) :
    freeTorusZeroDistance ρ k ≤ freeZeroDistance ρ k := by
  have hbounded : BddBelow (Set.range fun z : ℤ × ℤ => freeZeroDistance ρ
      (k + (2 * Real.pi * (z.1 : ℝ), 2 * Real.pi * (z.2 : ℝ)))) :=
    ⟨0, by rintro x ⟨z, rfl⟩; exact freeZeroDistance_nonneg ρ _⟩
  have h := ciInf_le hbounded (0 : ℤ × ℤ)
  have hz : k + (0, 0) = k := by ext <;> simp
  simpa [freeTorusZeroDistance, hz] using h

end TiltedIsing.Impl.Transfer
