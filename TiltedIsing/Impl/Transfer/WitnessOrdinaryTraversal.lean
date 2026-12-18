-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessSlotSplitEnvelope
public import TiltedIsing.Impl.RG.TorusFirstTreesMarkedSummation

/-! # Ordinary chart rates with traversal charged to the first-step reserve -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.RG
open scoped Classical ENNReal

/-- Multiplying a coefficient by the patch sign leaves its chart activity unchanged. -/
theorem witnessChartPlace_patchSign {T : RGTorusShape} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (s ε c : ℝ)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (P : RGTorusPattern T) (ch : TorusFirstTreesInputChart P) (z : ℂ) :
    witnessChartPlace cut y s ε c W B ch (torusFirstTreesPatchInputSign P * z) =
      witnessChartPlace cut y s ε c W B ch z := by
  simp only [witnessChartPlace, TorusFirstTreesInputChart.activity,
    torusFirstTrees_fatChartEnvelope, norm_div, norm_mul, torusFirstTreesPatchInputSign,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- A first-step rooted activity bound remains valid after the patch sign and internal
traversal are charged to its exponential reserve. -/
theorem witnessOrdinaryChart_rooted_le_of_budget {T : RGTorusShape}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (s ε c v v' : ℝ)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hreserve : v + 6 * s ≤ v')
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (ch : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (z : RGTorusPattern T → ℂ) (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (∑' P, if x ∈ rgTorusPatternSupport P then
      witnessChartPlace cut y s ε c W B (ch P) (torusFirstTreesPatchInputSign P * z P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P) else 0) ≤
    ∑' P, if x ∈ rgTorusPatternSupport P then
      ENNReal.ofReal ((ch P).activity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (z P) W B) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v')
        (rgTorusPatternSupport P) else 0 := by
  let activity (P : RGTorusPattern T) := ENNReal.ofReal ((ch P).activity cut y
    (2 * s + ε) (c * Real.exp (2 * s + ε)) (z P) W B)
  have h := torusFirstTrees_rootedMass_chargeInternalTraversal activity s v v' hs hv hreserve x
  convert h using 1
  apply tsum_congr
  intro P
  rw [witnessChartPlace_patchSign]
  simp only [witnessChartPlace, activity, ENNReal.ofReal_mul' (Real.exp_pos _).le]

end TiltedIsing.Impl.Transfer
