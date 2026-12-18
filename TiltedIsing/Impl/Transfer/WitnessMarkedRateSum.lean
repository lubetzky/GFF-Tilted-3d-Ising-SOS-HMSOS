-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessSlotSplit
import Mathlib.Tactic

/-! # Combining the two marked node rates -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.RG
open scoped Classical ENNReal

/-- Thin and fat bounds for the same split and charts add to a bound for the
marked node rate used in the rooted tree estimate. -/
theorem witnessMarkedRate_le_of_parts {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {marked : RGMarkedEnvelopeBounds D}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    {T : RGTorusShape} {hT : T ∈ D.tori}
    {x : QuotientHexVertex (rgPeriodLattice T.basis)} {s' : ℕ} {hs' : 1 ≤ s'}
    {cut : TorusFirstStepCutoff} {y : Fin 3 → ℂ}
    (sp : WitnessSlotSplit D marked β hβ ξ hξ T hT x s' hs' cut y)
    (s ε c u : ℝ)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (mt mf : ℝ≥0∞)
    (ht : (∑' P, witnessChartPlace cut y s ε c W B (TorusFirstTreesInputChart.ordinary P)
        (sp.mkT P) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
          (rgTorusPatternSupport P)) ≤ mt)
    (hf : (∑' P, witnessChartPlace cut y s ε c W B (sp.mkChart P)
        (sp.mkF P) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
          (rgTorusPatternSupport P)) ≤ mf) :
    (∑' P, sp.markPlace s ε c W B P * TiltedIsing.Impl.rootedTreeExpWeight
      (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤ mt + mf := by
  calc
    _ = (∑' P, witnessChartPlace cut y s ε c W B (TorusFirstTreesInputChart.ordinary P)
        (sp.mkT P) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
          (rgTorusPatternSupport P)) +
      (∑' P, witnessChartPlace cut y s ε c W B (sp.mkChart P)
        (sp.mkF P) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
          (rgTorusPatternSupport P)) := by
      simp only [WitnessSlotSplit.markPlace, add_mul, ENNReal.tsum_add]
    _ ≤ mt + mf := add_le_add ht hf

end TiltedIsing.Impl.Transfer
