-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorIncomingBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2PacketTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeCorrectedBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldOuterSectionLimit
import Mathlib.Tactic

/-! # All-degree marked mass at the corrected endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal NNReal

local instance successorEndpointSectorsOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The common outer norm and marked budget give joint all-degree mass
and translation covariance for the actual shell-zero source input. -/
theorem initialSourceSectors_of_outerCaps
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights) (y : DressedSourceParameter s.val b)
    (sites : ℕ ≃ HexCoord) (a c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ)
    (Bm : ℝ≥0∞) (hBm : Bm < ⊤) {κ ρ Ci Cg Co x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    let w := movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y
    ∀ hw : firstBulkSourceMarkedNorm w a c 0 < ⊤,
    let O := P.O i y
    let V₀ := physicalT2OuterInput Q P i y sites a c hw
    let so := infraredScale O.shell 0
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    firstBulkSourceMarkedNorm w a c σ ≤ Bm →
    JetKernelTreeShellControl gc κ so Ci Cg →
    (∀ u v : JetLeg × Pt, ‖gc.value u v‖ * jetKernelOneStepLineWeight κ so (u.2-v.2) ≤
      Co * so ^ (1 + (u.1.2.order + v.1.2.order))) →
    κ * Real.sqrt so ≤ a.val → so ≤ 1 →
    V₀.normAt κ ρ so ≤ ENNReal.ofReal x →
    1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1 →
    2 * ρ * Real.sqrt so / min 1 c.val < 1 →
    (Ci/Cg) * x ≤ 1/4 →
    let A := movingNativeChart O
    let V := physicalNativeUVBulkKernel O V₀
    let K : PosWord → Raw := fun e => physicalT2CorrectedSource Q P i y sites a c hw (e.1::e.2)
    let U := sourceInput A V K 0
    PhysicalT2SourceCovariant A.shell.p U ∧
      ∀ {m : ℕ} (typ : Fin m → Fin 3),
        Summable (correctionSectorRow U typ κ ρ (infraredScale A.shell 0)) := by
  intro w hw O V₀ so gc hMarked G hPoint hSpatial hScale hNorm hUnary hBranch hDegree hSmall A V K U
  let E : SourceWord → Raw := fun e => match e with
    | [] => V₀.value
    | f::fs => firstStepOrderedSourceEndpoint w O.shell.p (f,fs)
  let B := vacuumPlanarCorrectedCoefficientEnvelope gc E
  have hwT := physicalT2_packetMarked_translate Q P i y sites
  have hFinite := hNorm.trans_lt ENNReal.ofReal_lt_top
  have hReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq
    (ENNReal.toReal_ofReal hx.le)
  have hSmall' := (mul_le_mul_of_nonneg_left hReal (div_nonneg G.line_pos.le G.gram_pos.le)).trans hSmall
  obtain ⟨hSector, _, _⟩ := emittedNative_correctedSectorBudgets_of_outerCaps
    O V₀ w hwT a c σ hσ Bm hBm hMarked hρ hx G hPoint hSpatial hScale hNorm hUnary hBranch hDegree hSmall
  have hLimit := emittedSection_correctedInput_limit_of_outerCaps O V₀ w hwT a c σ hσ Bm hBm
    hMarked hρ G hPoint hSpatial hScale hFinite hUnary hBranch hDegree hSmall' E (fun _ _ _ _ => le_rfl)
  have hU : U = physicalNativeUVBulkSource O E := physicalT2_firstInput_eq_correctedSource
    Q P i y sites a c hw
  have hDom (e n a z) : ‖U e n a z‖ ≤ ‖B e n a z‖ := by
    rw [hU]
    exact le_of_tendsto (hLimit e n a z).2.norm (Eventually.of_forall (hLimit e n a z).1)
  refine ⟨?_, ?_⟩
  · intro t e
    rw [hU]
    exact physicalNativeUVBulkSource_translate_of_markedNorm Q (P.K i) P.packingSize
      (P.packing i) sites y O V₀ a c σ hσ (hMarked.trans_lt hBm) e t
  · intro m typ
    have hs : infraredScale A.shell 0 = so/2 := by
      simp only [A, so, infraredScale, pow_zero, div_one]
      rfl
    rw [hs]
    have hso : 0 < so/2 := half_pos G.scale_pos
    refine (hSector typ).of_nonneg_of_le (fun z => ?_) (fun z => ?_)
    · unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
      positivity
    · unfold correctionSectorRow correctionRelativeSourceMass
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left (hDom _ _ _ _)
      unfold correctionRetainedWordWeight
      positivity

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
