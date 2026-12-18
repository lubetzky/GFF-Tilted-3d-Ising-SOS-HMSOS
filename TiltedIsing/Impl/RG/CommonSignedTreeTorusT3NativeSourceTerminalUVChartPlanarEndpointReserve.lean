-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesProjectedInputs
import TiltedIsing.Impl.RG.HmsosRgAssemblyCounts
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The endpoint size pays the constant in the spatial estimate along
with the receiving, rooting and size weights. Each input has at least
one original edge, including the free source input. -/
theorem physicalFieldBarePlanar_endpointReserve_le_of_sizeBudget
    (P : TorusFirstTreesPlanarInput) (A : ℝ≥0∞) {σ δ θ u t budget : ℝ}
    (hθ : 0 ≤ θ) (hu : u ≤ θ) (hbudget : σ + δ + 2 * t + 2 * θ ≤ budget) :
    ENNReal.ofReal (Real.exp (θ * P.edges.card)) *
      ((ENNReal.ofReal (Real.exp (σ * P.edges.card)) *
        ENNReal.ofReal (Real.exp u * Real.exp (δ * P.edges.card))) *
        ENNReal.ofReal (Real.exp (2 * t * P.edges.card)) * A) ≤
      ENNReal.ofReal (Real.exp (budget * P.edges.card)) * A := by
  have hcard : 1 ≤ P.edges.card := by
    cases P with
    | inl p =>
        change 1 ≤ (rgPlanarPatternEdges p).card
        rw [rgPlanarPatternEdges_card]
        exact rgPlanarPatternSize_pos p
    | inr e => exact Finset.card_singleton _ |>.ge
  let n : ℝ := P.edges.card
  have hn : 1 ≤ n := by
    change (1 : ℝ) ≤ (P.edges.card : ℝ)
    exact_mod_cast hcard
  have hu' : u ≤ θ * n := hu.trans (le_mul_of_one_le_right hθ hn)
  have h : θ * n + σ * n + (u + δ * n) + 2 * t * n ≤ budget * n := by
    have hb := mul_le_mul_of_nonneg_right hbudget ((zero_le_one : (0:ℝ) ≤ 1).trans hn)
    nlinarith only [hu', hb]
  change ENNReal.ofReal (Real.exp (θ * n)) *
    ((ENNReal.ofReal (Real.exp (σ * n)) * ENNReal.ofReal (Real.exp u * Real.exp (δ * n))) *
      ENNReal.ofReal (Real.exp (2 * t * n)) * A) ≤ _
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.exp_add]
  simp only [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)) bot_le

end TiltedIsing.Impl.RG.Packet3
