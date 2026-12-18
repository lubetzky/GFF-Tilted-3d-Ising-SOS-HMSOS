-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedBalancedPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedSampledBulk
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedDivisor

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Lozenge Packet3 Transfer Weak51
open scoped Classical ENNReal NNReal

/-- Assemble the pre-stop shell inputs at the sampled degree. The same
ordinary periodization supplies the narrow chart error and the wide decoder. -/
theorem stoppedRegularCaps_of_sampledBulk_and_pinnedMass
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S)
    (UV : Algebra G.modes) (C : JetFlowConstants)
    {H I lo cPlanar κ κWide K Cp U M err : ℝ} (j : ℕ)
    (hWideRate : κWide ≤ C.κ) (hU : 0 ≤ U)
    (hCost : lastMode_physicalShellGramCost H I lo C.c₁ cPlanar ≤ C.cΓ)
    (hz : |T.normalization.z (j + 1)| ≤ 1 / 192)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) (R : NNReal) :
    let D := T.native
    let A := movingNativeChart T.outer
    let s := infraredScale D.shell j
    let Γ := torusFirstStepModePeriodLattice S
    let V := sourceRGSourceFreeInput D T.shells T.prescription T.compensated j
    let project := ExteriorAlgebra.map (G.projection D j)
    let field n := sourceRGSourceFieldDifference D T.shells T.prescription T.compensated T.sourceField j X (n+2)
    let e := fun i : Fin (Fintype.card E) => selectedPatchFourierCoord ((Fintype.equivFin E).symm i).val.1
    let ζ := T.prescription.normalization j
    let cg := lastMode_physicalShellGramCost H I lo C.c₁ cPlanar
    ∀ (Q Qplane Qwide : FiniteVolumeJetChart Γ),
    WitnessGridChartBalanced Q ∧
      project (physicalT3NativeRegularPrepared G A (PhysicalT2BulkHistory.state A T.compensated) UV j) =
        project (G.read D κ C.ρ j Q) ∧ ‖Q - Qplane‖ ≤ err ∧
      finiteVolumeJetChartDecode Γ κ C.ρ s Qplane = finiteVolumeJetChartDecode Γ κWide C.ρ s Qwide →
    (V.normAt C.κ C.ρ s ≤ ENNReal.ofReal U) →
    SourceRGShellBounds D j K C.c₁ cPlanar (T.shells j) →
    (∀ (l r : JetLeg) (z : ℤ × ℤ), ‖(sourceRGShellPairing D (T.shells j)).value (l, z) (r, 0)‖ *
      jetKernelOneStepLineWeight K s z ≤ Cp * s ^ (1 + (l.2.order + r.2.order))) →
    planarSourcedJetRowNorm e field 2 κWide C.ρ s ≤ ENNReal.ofReal ((7 / 3 : ℝ) ^ j * M) →
    SourceRGOrdinaryWickWordBudget (sourceRGPairing D T.shells j) (T.runningSourceInput j E) C.ρ s ζ R →
    SourceRGShellBounds D j K C.c₁ cPlanar (T.shells j) ∧
    (∀ (l r : JetLeg) (z : ℤ × ℤ), ‖(sourceRGShellPairing D (T.shells j)).value (l, z) (r, 0)‖ *
      jetKernelOneStepLineWeight K s z ≤ Cp * s ^ (1 + (l.2.order + r.2.order))) ∧
    WitnessGridChartBalanced Q ∧
    project (physicalT3NativeRegularPrepared G A (PhysicalT2BulkHistory.state A T.compensated) UV j) =
      project (G.read D κ C.ρ j Q) ∧ ‖Q - Qplane‖ ≤ err ∧
    finiteVolumeJetChartDecode Γ κ C.ρ s Qplane = finiteVolumeJetChartDecode Γ κWide C.ρ s Qwide ∧
    (V.normAt κWide C.ρ s).toReal ≤ U ∧
    planarSourcedJetRowNorm e field 2 κWide C.ρ s ≤ ENNReal.ofReal ((7 / 3 : ℝ) ^ j * M) ∧
    ζ ≠ 0 ∧ (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / C.ρ)) ≤ 1 ∧
    SourceRGOrdinaryWickWordBudget (sourceRGPairing D T.shells j) (T.runningSourceInput j E) C.ρ s ζ R := by
  intro D A s Γ V project field e ζ cg Q Qplane Qwide hOrd hNorm hShell hPoint hMass hWick
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hNormWide := (V.normAt_le_of_spatialWeight_le hs hWideRate).trans hNorm
  have hNormReal : (V.normAt κWide C.ρ s).toReal ≤ U := by
    simpa only [ENNReal.toReal_ofReal hU] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hNormWide
  obtain ⟨hζ, _, _, hBoost⟩ := T.nativeState_degreeReserves_of_smallRatio hT C hCost j hz
  rw [T.nativeState_divisor_eq_prescription hT j] at hζ hBoost
  exact ⟨hShell, hPoint, hOrd.1, hOrd.2.1, hOrd.2.2.1, hOrd.2.2.2,
    hNormReal, hMass, hζ, hBoost, hWick⟩

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

end
