-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformBareSymbolClearance
import TiltedIsing.Impl.RG.CoefficientRgF54CutoffCaps
import Mathlib.Tactic

/-! # Linear clearance at the first-step fast cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers

/-- The bare symbol has clearance proportional to the excluded radius.
The constant is uniform over normalized compact liquid weights and
radii below one. -/
theorem physicalItem4_bareSymbol_scaleClearance (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ w ∈ W.weights, ∀ k ∈ momentumSquare,
        r ≤ momentumNorm (k - liquidRootPlus w) →
        r ≤ momentumNorm (k - liquidRootMinus w) →
        c * r ≤ ‖kasteleynSymbol w k‖
    := by
  obtain ⟨K, e, hK, he⟩ := W.exists_normalizedChart
  obtain ⟨_, _, R, cLocal, cAway, _, _, _, hLocalPos, hAwayPos, _, _, hLocal, hAway⟩ :=
    fatPattern_uniformSimpleZeroBounds K hK
  refine ⟨min cLocal cAway, lt_min hLocalPos hAwayPos, ?_⟩
  intro r hr hr₁ w hw k hk hp hm
  let i : W.weights := ⟨w, hw⟩
  let x : NormalizedLiquidWeight := (e i).val
  have hx : x ∈ K := (e i).property
  have hWeight : x.toLiquidHoneycombWeights = w := he i
  have hRoot (b : Bool) : normalizedLiquidRoot x b =
      if b then liquidRootPlus w else liquidRootMinus w := by
    rw [← hWeight]
    cases b <;> simp [normalizedLiquidRoot, normalizedLiquidAngle₁,
      normalizedLiquidAngle₂, liquidRootPlus, liquidRootMinus, liquidRootAngle₁,
      liquidRootAngle₂, NormalizedLiquidWeight.toLiquidHoneycombWeights]
  have hSymbol : normalizedLiquidSymbol x k = kasteleynSymbol w k := by
    rw [← hWeight]
    simp [normalizedLiquidSymbol, kasteleynSymbol, NormalizedLiquidWeight.toLiquidHoneycombWeights]
  rw [← hSymbol]
  have hNear (b : Bool) (hb : r ≤ momentumNorm (k - normalizedLiquidRoot x b))
      (hR : momentumNorm (k - normalizedLiquidRoot x b) < R) :
      min cLocal cAway * r ≤ ‖normalizedLiquidSymbol x k‖ := by
    have H := hLocal x hx b (k - normalizedLiquidRoot x b) hR
    rw [show normalizedLiquidRoot x b + (k - normalizedLiquidRoot x b) = k by abel] at H
    exact (mul_le_mul (min_le_left _ _) hb hr.le hLocalPos.le).trans H
  by_cases hPlus : momentumNorm (k - liquidRootPlus w) < R
  · exact hNear true (by simpa only [hRoot, if_true] using hp)
      (by simpa only [hRoot, if_true] using hPlus)
  by_cases hMinus : momentumNorm (k - liquidRootMinus w) < R
  · exact hNear false (by simpa only [hRoot, Bool.false_eq_true, if_false] using hm)
      (by simpa only [hRoot, Bool.false_eq_true, if_false] using hMinus)
  have hFar : R ≤ normalizedLiquidRootDistance x k := by
    simpa only [normalizedLiquidRootDistance, hRoot, if_true, Bool.false_eq_true,
      if_false, le_min_iff] using And.intro (le_of_not_gt hPlus) (le_of_not_gt hMinus)
  exact (mul_le_mul (min_le_right _ _) hr₁ hr.le hAwayPos.le).trans
    (by simpa only [mul_one] using hAway x hx k hk hFar)

end TiltedIsing.Impl.RG.Packet3
