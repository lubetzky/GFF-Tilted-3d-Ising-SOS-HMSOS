-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeTrajectory
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
import TiltedIsing.Impl.RG.CriticalFlowHistoryCoordinates

/-! # The compensated source trajectory on the chosen matched member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal

local instance packetFiveResponseMemberFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The native source trajectory uses the coordinates of the causal
matched flow on the chosen member. The ordinary source-free
history, normalized shells, and compensated endpoint agree on every
scale, so the marked estimates and the ordinary tree expansion refer to
the same member (Theorem 5.29 [`thm:matched-bulk-flow`]; §5.5.1 [`sec:bulk-sources`]). -/
theorem physicalPacketFive_nativeResponseMember_of_causalMatch
    {F : Family} {β x y : ℝ} (hb : β ∈ (F.D.slice β).betaRange) (hx : (x, y) ∈ F.K)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (z : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (a : {u : ℝ // 0 < u}) (ε : ConditionalRGDegreeParameter) {d κ ρ : ℝ} :
    let hξ := coefficientRgSlopeMemSlice F.range hx β
    let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hb (x, y) hξ)
    let c : {v : ℝ // 0 < v} := ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩
    let bulk := movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites z
    ∀ (hm : firstBulkSourceMarkedNorm bulk a c 0 ≤ ENNReal.ofReal d),
    let D := physicalNativeShellChart (movingNativeChart (P.O i z))
    let V := physicalNativeUVBulkKernel (P.O i z)
      (physicalT2OuterInput Q P i z sites a c (hm.trans_lt ENNReal.ofReal_lt_top))
    ∀ (M : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ),
      M.initialInteraction = V → M.FlowIsCausal →
      ∃ coordinates : SourceCriticalCoordinates,
        let T : Packet8NativeTrajectoryAt hb hx i.val d :=
          ⟨W, support, s, b, P, i, rfl, sites, a, ε, z, hm, coordinates⟩
        T.compensated = M.initialInteraction ∧
        T.history = M.flow.history ∧ T.normalization.Z = M.referenceNormalization ∧
        T.shells = M.normalizedShells ∧ T.prescription = M.prescribedHistory ∧
        (∀ j, coefficientRgSampledIntegratedAction T.native T.shells T.prescription T.compensated j =
          M.flow.action.action j) ∧
        ∀ j, ConditionalRenormalizedTreesSampledRepresentationStatement T.native T.shells
          T.prescription T.compensated κ ρ j := by
  intro hξ Q c bulk hm D V M hV hCausal
  obtain ⟨t, coordinates, _, _, hInitial, hHistory, _, hZ, hShells, hPrescribed, hAction⟩ := hCausal
  let T : Packet8NativeTrajectoryAt hb hx i.val d :=
    ⟨W, support, s, b, P, i, rfl, sites, a, ε, z, hm, coordinates⟩
  have hComp : T.compensated = M.initialInteraction := hV.symm
  have hQuartic : T.initialReadout.quartic.re = t := by
    have h := congrArg (fun J : JetLocalCoefficients => J.quartic.re) hInitial
    change (M.initialInteraction.localReadout (infraredScale (criticalHalfCutoff D).shell 0)).quartic.re =
      criticalHistoryQuartic t coordinates.2.2 0 at h
    rw [criticalHistoryQuartic_zero, ← hComp] at h
    exact h
  have hH : T.history = sourceCriticalHistoryOfCoordinates t coordinates := by
    unfold Packet8NativeTrajectoryAt.history
    rw [hQuartic]
  have hZ' : T.normalization.Z = M.referenceNormalization := by
    unfold Packet8NativeTrajectoryAt.normalization
    rw [hH]
    exact hZ.symm
  have hShells' : T.shells = M.normalizedShells := by
    unfold Packet8NativeTrajectoryAt.shells Packet8NativeTrajectoryAt.normalization
    rw [hH]
    exact hShells.symm
  have hPrescribed' : T.prescription = M.prescribedHistory := by
    unfold Packet8NativeTrajectoryAt.prescription Packet8NativeTrajectoryAt.normalization
    rw [hH]
    exact hPrescribed.symm
  refine ⟨coordinates, hComp, hH.trans hHistory.symm, hZ', hShells', hPrescribed', ?_, ?_⟩
  · intro j
    rw [hShells', hPrescribed', hComp]
    exact (hAction j).symm
  · intro j
    rw [hShells', hPrescribed', hComp]
    exact M.sourceFreeTreeExpansion j

end TiltedIsing.Impl.RG.Packet3
