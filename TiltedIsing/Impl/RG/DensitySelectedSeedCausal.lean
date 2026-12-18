-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySeedWeights
public import TiltedIsing.Impl.RG.SelectedCausalFlowCaps

/-! # Shared causal constants for the initial density chart -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Weak51 TiltedIsing.Impl.Transfer

/-- The same selected flow constants give the ordinary cap and the marked
initial state, including at any smaller positive spatial rate. -/
@[expose] def Packet8SelectedSeedCausalFlowCapsAlong
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {support : P188.Pos} (P : P188.Selection F W support) : Prop :=
  ∃ (C : JetFlowConstants) (B M K cPlanar Cp : ℝ),
    0 < B ∧ 0 < M ∧ 0 < K ∧ 0 < cPlanar ∧ 0 < Cp ∧
    50 * Real.sqrt cPlanar ≤ C.ρ ∧
    P188.Along P (fun _ T => T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp) ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ C.κ → P.InitialSingletonRemainder κ C.ρ

/-- The joint cap supplies the original selected ordinary cap. -/
theorem Packet8SelectedSeedCausalFlowCapsAlong.toCausalFlowCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {support : P188.Pos} {P : P188.Selection F W support}
    (h : Packet8SelectedSeedCausalFlowCapsAlong P) : Packet8SelectedCausalFlowCapsAlong P := by
  obtain ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hDegree, hAlong, _⟩ := h
  exact ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hDegree, hAlong⟩

/-- Retain a degree floor evaluated at the same flow weight as the initial state. -/
@[expose] def Packet8SelectedSeedCausalFlowCapsAlongWithDegreeFloor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {support : P188.Pos} (P : P188.Selection F W support)
    (degreeFloor : P188.Pos → P188.Pos → P188.Pos → ℝ) : Prop :=
  ∃ (C : JetFlowConstants) (B M K cPlanar Cp : ℝ),
    0 < B ∧ 0 < M ∧ 0 < K ∧ 0 < cPlanar ∧ 0 < Cp ∧
    50 * Real.sqrt cPlanar ≤ C.ρ ∧ degreeFloor ⟨C.κ, C.κ_pos⟩
      ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩ ≤ C.ρ ∧
    P188.Along P (fun _ T => T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp) ∧
    (∀ κ : ℝ, 0 < κ → κ ≤ C.κ → P.InitialSingletonRemainder κ C.ρ) ∧
    P188.Along P (fun d T =>
      ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
        flow.initialInteraction = T.compensated ∧ flow.FlowIsCausal ∧
        flow.UniformBounds B criticalHistoryExponent ∧ flow.dBeta = d ∧ T.history = flow.flow.history)

/-- Forget the additional degree floor. -/
theorem Packet8SelectedSeedCausalFlowCapsAlongWithDegreeFloor.toSeedCausalFlowCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {support : P188.Pos} {P : P188.Selection F W support}
    {degreeFloor : P188.Pos → P188.Pos → P188.Pos → ℝ}
    (h : Packet8SelectedSeedCausalFlowCapsAlongWithDegreeFloor P degreeFloor) :
    Packet8SelectedSeedCausalFlowCapsAlong P := by
  obtain ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hDegree, _, hAlong, hSeed, _⟩ := h
  exact ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hDegree, hAlong, hSeed⟩

end TiltedIsing.Impl.RG
