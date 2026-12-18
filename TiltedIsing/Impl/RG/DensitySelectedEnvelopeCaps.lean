-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedSeedCausal
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYRunningMajorant

/-! # Corrected envelope reserve at the selected causal weights -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Weak51 TiltedIsing.Impl.Transfer
open scoped NNReal

/-- Common running disc and ordinary Wick rows at the selected causal prices. -/
@[expose] def Packet8SelectedRunningDisc {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (C : JetFlowConstants) : Prop :=
  ∃ (R B : ℝ) (r : Finset CoefficientRgEdge → ℝ≥0),
    FiniteWindow.TwoRun.P8RunningDisc T C.κ C.ρ R B r ∧
    ∀ j E, SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) C.ρ (infraredScale T.native.shell j)
      (T.prescription.normalization j) (r E)

/-- Causal caps and the running-disc evidence on the same stopped picks. -/
@[expose] def Packet8SelectedCausalFlowCapsAlongWithRunningDisc
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    (P : P188.Selection F W support) : Prop :=
  ∃ (C : JetFlowConstants) (B M K cPlanar Cp : ℝ),
    0 < B ∧ 0 < M ∧ 0 < K ∧ 0 < cPlanar ∧ 0 < Cp ∧
    50 * Real.sqrt cPlanar ≤ C.ρ ∧
    P188.Along P (fun _ T => T.IsMatched ∧
      Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp) ∧
    P188.Along P (fun _ T => Packet8SelectedRunningDisc T C)

/-- Recover the causal-flow caps at the prices of the running disc. -/
theorem Packet8SelectedCausalFlowCapsAlongWithRunningDisc.toCausalFlowCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : P188.Pos}
    {P : P188.Selection F W support}
    (h : Packet8SelectedCausalFlowCapsAlongWithRunningDisc P) :
    Packet8SelectedCausalFlowCapsAlong P := by
  obtain ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hAlong, _⟩ := h
  exact ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hAlong⟩

/-- The corrected germ can be read at one eighth of the causal
spatial weight, with the full causal degree weight at the first native scale. -/
@[expose] def P188.Selection.CorrectedDensityEnvelope
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {support : P188.Pos} (P : P188.Selection F W support) (C : JetFlowConstants) : Prop :=
  C.ρ * Real.sqrt (P.s.val / 2) ≤ 1 ∧
  ∃ (a K : P188.Pos) (r : ℝ≥0), 0 < r ∧ C.κ / 8 * Real.sqrt (P.s.val / 2) ≤ a.val ∧
    P188.Along P fun _ T => P188.Corrected T a ⟨1, one_pos⟩ K r

/-- Retain the corrected density envelope for the same constants that
supply the causal cap, degree floor and initial singleton remainder. -/
@[expose] def Packet8SelectedSeedCausalFlowCapsAlongWithEnvelope
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {support : P188.Pos} (P : P188.Selection F W support)
    (degreeFloor : P188.Pos → P188.Pos → P188.Pos → ℝ) : Prop :=
  ∃ (C : JetFlowConstants) (B M K cPlanar Cp : ℝ),
    0 < B ∧ 0 < M ∧ 0 < K ∧ 0 < cPlanar ∧ 0 < Cp ∧
    50 * Real.sqrt cPlanar ≤ C.ρ ∧ degreeFloor ⟨C.κ, C.κ_pos⟩
      ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩ ≤ C.ρ ∧
    P188.Along P (fun _ T => T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp) ∧
    (∀ κ : ℝ, 0 < κ → κ ≤ C.κ → P.InitialSingletonRemainder κ C.ρ) ∧
    (P188.Along P fun d T =>
      ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
        flow.initialInteraction = T.compensated ∧ flow.FlowIsCausal ∧
        flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta = d ∧ T.history = flow.flow.history) ∧
    P.CorrectedDensityEnvelope C ∧
    P188.Along P (fun _ T => Packet8SelectedRunningDisc T C)

/-- Project the original selected flow cap with a degree floor. -/
theorem Packet8SelectedSeedCausalFlowCapsAlongWithEnvelope.toDegreeFloor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {support : P188.Pos} {P : P188.Selection F W support}
    {degreeFloor : P188.Pos → P188.Pos → P188.Pos → ℝ}
    (h : Packet8SelectedSeedCausalFlowCapsAlongWithEnvelope P degreeFloor) :
    Packet8SelectedSeedCausalFlowCapsAlongWithDegreeFloor P degreeFloor := by
  obtain ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hDegree, hAlong, hSeed, hExact, _, _⟩ := h
  exact ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hDegree, hAlong, hSeed, hExact⟩

end TiltedIsing.Impl.RG
