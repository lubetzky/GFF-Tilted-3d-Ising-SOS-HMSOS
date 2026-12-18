-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessOrdinaryTraversal

/-! # Combining the ordinary thin and fat rooted rates -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.RG
open scoped Classical ENNReal

/-- The two first-step rooted budgets supply the ordinary activity budget after
charging both internal traversals to the same reserve. -/
theorem witnessOrdinaryRate_le_of_budgets {T : RGTorusShape}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (s ε c v v' : ℝ)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hreserve : v + 6 * s ≤ v')
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (ch₁ ch₂ : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (z₁ z₂ : RGTorusPattern T → ℂ) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (δ₁ δ₂ : ℝ≥0∞)
    (h₁ : (∑' P, if x ∈ rgTorusPatternSupport P then
      ENNReal.ofReal ((ch₁ P).activity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (z₁ P) W B) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v')
          (rgTorusPatternSupport P) else 0) ≤ δ₁)
    (h₂ : (∑' P, if x ∈ rgTorusPatternSupport P then
      ENNReal.ofReal ((ch₂ P).activity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (z₂ P) W B) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v')
          (rgTorusPatternSupport P) else 0) ≤ δ₂) :
    (∑' P, if x ∈ rgTorusPatternSupport P then
      (witnessChartPlace cut y s ε c W B (ch₁ P) (torusFirstTreesPatchInputSign P * z₁ P) +
       witnessChartPlace cut y s ε c W B (ch₂ P) (torusFirstTreesPatchInputSign P * z₂ P)) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P) else 0) ≤
      δ₁ + δ₂ := by
  have ht := witnessOrdinaryChart_rooted_le_of_budget cut y s ε c v v' hs hv hreserve W B ch₁ z₁ x
  have hf := witnessOrdinaryChart_rooted_le_of_budget cut y s ε c v v' hs hv hreserve W B ch₂ z₂ x
  calc
    _ = (∑' P, if x ∈ rgTorusPatternSupport P then
      witnessChartPlace cut y s ε c W B (ch₁ P) (torusFirstTreesPatchInputSign P * z₁ P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P) else 0) +
      (∑' P, if x ∈ rgTorusPatternSupport P then
      witnessChartPlace cut y s ε c W B (ch₂ P) (torusFirstTreesPatchInputSign P * z₂ P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P) else 0) := by
          rw [← ENNReal.tsum_add]
          congr 1
          funext P
          split <;> simp_all [add_mul]
    _ ≤ δ₁ + δ₂ := add_le_add (ht.trans h₁) (hf.trans h₂)

end TiltedIsing.Impl.Transfer
