-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Shell
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalNativeEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalOrderedInitial
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelReferenceGenerated
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange

/-! # The endpoint and the reference part of the physical history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal

local instance physicalT2FieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The native patches inherit the separation of the outer patches. -/
theorem physicalT2_nativeSeparated (O : AdaptedInfraredCutoffData) :
    ∀ i j, i ≠ j →
      2 * (movingNativeScale O.shell.dStar).val < momentumTorusDistance (O.shell.p i) (O.shell.p j) := by
  intro i j hij
  have hs := O.shell.dStar.property
  have hd := O.shell.zero_separation
  change 2 * (O.shell.dStar.val / 2) < _
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · change 2 * (O.shell.dStar.val / 2) < momentumTorusDistance (O.shell.p 0) (O.shell.p 1)
    linarith
  · change 2 * (O.shell.dStar.val / 2) < momentumTorusDistance (O.shell.p 1) (O.shell.p 0)
    rw [momentumTorusDistance_comm]
    linarith
  · exact (hij rfl).elim

/-- The compensated ordinary endpoint in the original outer units. Its
finite anchored norm follows from the marked budget at order zero. -/
@[expose] noncomputable def physicalT2OuterInput
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x})
    (hMarked : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 < ⊤) :
    JetKernel (P.O i y).shell.p :=
  let O := P.O i y
  have hK : anchoredKernelNorm
      (movingFirstStepSignedKernel Q (P.K i) P.packingSize (P.packing i) 1 sites y) a c ≠ ⊤ := by
    rw [firstBulkSourceMarkedNorm_zero] at hMarked
    simpa only [movingFirstStepBulkKernel_zero_index] using hMarked.ne
  let V := movingFirstStepPhysicalInteraction Q P.packingSize (P.packing i) (P.K i) y sites a c
    (movingNativeScale O.shell.dStar) O.shell.p (physicalT2_nativeSeparated O) hK
  coefficientRgCompensatedInitialInteraction V.toJetKernel O.shell.dStar.val y.val

/-- Ordered endpoint on the native chart, after the single correction of
the low-pass. The zero word has the compensating jet and every positive
word uses the same split and the intrinsic Taylor slots. -/
@[expose] noncomputable def physicalT2CorrectedSource
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x})
    (hMarked : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 < ⊤) :
    SourceWord → Raw :=
  let O := P.O i y
  physicalNativeUVBulkSource O fun
    | [] => (physicalT2OuterInput Q P i y sites a c hMarked).value
    | e :: es => firstStepOrderedSourceEndpoint
        (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) O.shell.p (e, es)

/-- The corrected ordinary input is the zero word of the corrected source
input, at half the original scale and with the initial fields unchanged. -/
theorem physicalT2_correctedEndpoint_nil_of_markedNorm
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x})
    (hMarked : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 < ⊤) :
    let O := P.O i y
    let V := physicalT2OuterInput Q P i y sites a c hMarked
    (physicalT2CorrectedSource Q P i y sites a c hMarked) [] =
      (physicalNativeUVBulkKernel O V).value ∧
    infraredScale (physicalKernelChart (movingNativeChart O) false).shell 0 = s.val / 2
    := by
  intro O V
  refine ⟨physicalNativeUVBulkSource_nil O V _ rfl, ?_⟩
  have hs : O.shell.dStar = s := (P.chart i y).1
  change O.shell.dStar.val / 2 / (2 : ℝ)^0 = s.val / 2
  rw [hs, pow_zero, div_one]

/-- Extend a complex prefix by zero beyond the last shell in the prefix. -/
@[expose] def physicalT2ExtendPrefix {j : ℕ} (v : Fin (j + 1) → ℂ) (k : ℕ) : ℂ :=
  if hk : k ≤ j then v ⟨k, Nat.lt_succ_of_le hk⟩ else 0

/-- Reference scalar on the common prefix. The computation has only
local quartic inputs and dressed linear shells, with the native cutoff.
The quotient extracts the coefficient of the unit kinetic slope. -/
@[expose] noncomputable def physicalT2ReferenceScalar (A : AdaptedInfraredCutoffData) :
    ReferenceScalar :=
  fun j q z =>
    let D := physicalNativeShellChart A
    let R := criticalComplexCanonicalUnrescaled D
      (criticalComplexPureHistory (physicalT2ExtendPrefix q))
      (.zero D.shell.p) (physicalT2ExtendPrefix z) true j
    (R.localReadout (infraredScale D.shell (j + 1))).slope 0 0 /
      linearDispersion A.shell 0 (jetMomentumBasis 0)

/-- On the generated physical history, the reference step uses the same
quartic prefix and the same incoming ratios as the full step. -/
theorem physicalT2_referenceRatio (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (v₀ : JetFlowLocalVector) (j : ℕ) :
    let D := physicalNativeShellChart A
    let C := physicalKernelChart A false
    let u := C.referenceGenerated (physicalT2ReferenceScalar A) V v₀ j
    let R := criticalComplexCanonicalUnrescaled D
      (criticalComplexPureHistory (physicalT2ExtendPrefix (quarticPrefix u.1)))
      (.zero D.shell.p) (physicalShellRatio u.1) true j
    KernelChart.z (C.referenceGenerated (physicalT2ReferenceScalar A) V v₀ (j + 1)).1 =
      (R.localReadout (infraredScale D.shell (j + 1))).slope 0 0 / C.unitJet 0 0
    := by
  intro D C u R
  change KernelChart.z (C.referenceAdvance (physicalT2ReferenceScalar A) u).1 = _
  rw [KernelChart.referenceAdvance_ratio]
  rfl

end TiltedIsing.Impl.RG.Packet3
