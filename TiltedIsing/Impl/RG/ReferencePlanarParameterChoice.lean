-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointMarkUniform
import Mathlib.Tactic

/-! # Decay parameter selection for planar initial marks -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Positive decay parameters can simultaneously satisfy the endpoint and
sampling reserves. This is the real-parameter part of the selection. -/
theorem referencePlanar_decay_parameter_choice
    (κ c₀ cT s : ℝ) (hκ : 0 < κ) (hc₀ : 0 < c₀) (hcT : 0 < cT)
    (hs : 0 < s) :
    ∃ κ₁ κr : ℝ, 0 < κ₁ ∧ κ₁ ≤ κ ∧ κ₁ ≤ c₀ * Real.sqrt s / 4 ∧
      0 < κr ∧ κr ≤ cT ∧ 2 * κr * Real.sqrt s ≤ 2 * κ₁ := by
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  let κ₁ := min κ (c₀ * Real.sqrt s / 4) / 2
  have hκ₁ : 0 < κ₁ := by
    dsimp [κ₁]
    positivity
  have hκ₁κ : κ₁ ≤ κ := by
    dsimp [κ₁]
    have := min_le_left κ (c₀ * Real.sqrt s / 4)
    linarith
  have hκ₁c : κ₁ ≤ c₀ * Real.sqrt s / 4 := by
    dsimp [κ₁]
    have := min_le_right κ (c₀ * Real.sqrt s / 4)
    have hp : 0 ≤ c₀ * Real.sqrt s / 4 := by positivity
    linarith
  let κr := min cT (κ₁ / (2 * Real.sqrt s))
  have hκr : 0 < κr := by
    dsimp [κr]
    positivity
  refine ⟨κ₁, κr, hκ₁, hκ₁κ, hκ₁c, hκr, min_le_left _ _, ?_⟩
  have h := min_le_right cT (κ₁ / (2 * Real.sqrt s))
  dsimp [κr]
  have hh : min cT (κ₁ / (2 * Real.sqrt s)) * (2 * Real.sqrt s) ≤ κ₁ :=
    (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt s)).mp h
  nlinarith

/-- A strictly positive degree weight can be chosen to make the geometric
series ratio smaller than one, for any finite nonnegative constants. -/
theorem referencePlanar_degree_parameter_choice
    (S B ε : ℝ) (hS : 0 ≤ S) (hB : 0 ≤ B) (hε : 0 ≤ ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ 4 * (2 * ρ * S * B) * ε < 1 := by
  let A := 8 * S * B * ε
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let ρ : ℝ := 1 / (1 + A)
  have hd : 0 < 1 + A := by linarith
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨ρ, hρ, ?_⟩
  have hh : ρ * A < 1 := by
    dsimp [ρ]
    have ht : A / (1 + A) < 1 := (div_lt_one hd).2 (by linarith)
    simpa [div_eq_mul_inv, mul_comm] using ht
  dsimp [A] at hh
  nlinarith

/-- Extended-nonnegative-real version of the geometric reserve, with a
finite coefficient as in the planar endpoint bound. -/
theorem referencePlanar_degree_parameter_choice_ennreal
    (S ε : ℝ) (B : ℝ≥0∞) (hS : 0 ≤ S) (hε : 0 ≤ ε) (hB : B ≠ ⊤) :
    ∃ ρ : ℝ, 0 < ρ ∧
      4 * (ENNReal.ofReal (2 * ρ * S) * B) * ENNReal.ofReal ε < 1 := by
  obtain ⟨ρ, hρ, h⟩ := referencePlanar_degree_parameter_choice S B.toReal ε hS
    ENNReal.toReal_nonneg hε
  refine ⟨ρ, hρ, ?_⟩
  have ht : ENNReal.ofReal (4 * (2 * ρ * S * B.toReal) * ε) < 1 :=
    ENNReal.ofReal_lt_one.mpr h
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (2 * ρ * S * B.toReal)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (4 : ℝ)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ρ * S),
    ENNReal.ofReal_toReal hB] at ht
  simpa using ht

end TiltedIsing.Impl.RG
