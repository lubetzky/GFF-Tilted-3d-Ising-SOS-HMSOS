-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeSectionMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldOuterSectionLimit
import Mathlib.Tactic

/-! # Translation on the canonical ordered endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51
open scoped ENNReal NNReal

local instance physicalT2PacketTranslationOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem physicalT2_fieldTranslation_strictMono (d : HexCoord) :
    @StrictMono FieldOccurrence FieldOccurrence physicalT2PacketTranslationOrder.toPreorder
      physicalT2PacketTranslationOrder.toPreorder (firstBulkFieldTranslation d) := by
  intro u v h
  change toLex (u.1,toLex u.2) < toLex (v.1,toLex v.2) at h
  change toLex (u.1,toLex (u.2+firstBulkFourierShift d)) <
    toLex (v.1,toLex (v.2+firstBulkFourierShift d))
  rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨h₀,h⟩
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  · apply Prod.Lex.toLex_lt_toLex.mpr
    refine Or.inr ⟨h₀,?_⟩
    change toLex u.2 < toLex v.2 at h
    rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨h₁,h₂⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (add_lt_add_left h (firstBulkFourierShift d).1))
    · exact Prod.Lex.toLex_lt_toLex.mpr
        (Or.inr ⟨congrArg (· + (firstBulkFourierShift d).1) h₁,add_lt_add_left h₂ (firstBulkFourierShift d).2⟩)

private theorem physicalT2_transportSign_eq_one (d : HexCoord) (S : Finset FieldOccurrence) :
    initialEndpoint_transportSign (firstBulkFieldTranslation d) S = 1 := by
  let f := firstBulkFieldTranslation d
  let T := S.image f
  have hT : T.card = S.card := Finset.card_image_of_injective _ f.injective
  have hm (i : Fin S.card) : (f ∘ initialEndpoint_supportTuple S) i ∈ T := by
    apply Finset.mem_image_of_mem
    exact S.orderEmbOfFin_mem rfl i
  have hmono : @StrictMono (Fin S.card) FieldOccurrence inferInstance
      physicalT2PacketTranslationOrder.toPreorder (f ∘ initialEndpoint_supportTuple S) := by
    intro i j hij
    have hlt := (@OrderEmbedding.lt_iff_lt (Fin S.card) FieldOccurrence inferInstance
      physicalT2PacketTranslationOrder.toPreorder (S.orderEmbOfFin (rfl : S.card = S.card)) i j).mpr hij
    exact physicalT2_fieldTranslation_strictMono d hlt
  have h := Finset.orderEmbOfFin_unique hT hm hmono
  unfold initialEndpoint_transportSign initialEndpoint_orderingSign
  rw [h]
  have hword : initialEndpoint_word (T.orderEmbOfFin hT) = initialEndpoint_exteriorBasis T := by
    rw [initialEndpoint_exteriorBasis, ExteriorAlgebra.basis_apply_ofCard _ hT,
      ExteriorAlgebra.ιMulti_family]
    rfl
  rw [hword,Finset.image_orderEmbOfFin_univ,Module.Basis.repr_self]
  simp

/-- The canonical lexicographic exterior order is preserved by
simultaneous physical translation of the packet coefficients. -/
theorem physicalT2_packetMarked_translate
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord) :
    let w := movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y
    ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m := by
  intro w d S m
  by_cases hS : FirstTreePhysicalSupport S
  · exact (movingFirstStepBulkKernel_translate Q (P.K i) P.packingSize (P.packing i) sites y d S hS
      m).trans (by rw [physicalT2_transportSign_eq_one,mul_one])
  · have hST : ¬ FirstTreePhysicalSupport (S.image (firstBulkFieldTranslation d)) :=
      fun h => hS ((firstBulkPhysicalSupport_translate d S).1 h)
    by_cases hm : m = 0
    · subst m
      simp [w,movingFirstStepBulkKernel,movingMultiIndexShift_eq_zero,movingFirstStepSignedKernel,hS,hST]
    · have hm' : movingMultiIndexShift d m ≠ 0 := fun h => hm ((movingMultiIndexShift_eq_zero d m).mp h)
      simp [w,movingFirstStepBulkKernel,hm,hm',hS,hST]

/-- At shell zero the source preparation has unit field divisor
and agrees with the corrected source endpoint on every word. -/
theorem physicalT2_firstInput_eq_correctedSource
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord) (a c : {x : ℝ // 0 < x})
    (hw : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 < ⊤) :
    let O := P.O i y
    let A := movingNativeChart O
    let C := physicalKernelChart A false
    let V := physicalNativeUVBulkKernel O (physicalT2OuterInput Q P i y sites a c hw)
    let R : PosWord → Raw := fun e => physicalT2CorrectedSource Q P i y sites a c hw (e.1::e.2)
    let u := PhysicalT2BulkHistory.state A V
    C.sourceInput (u 0) R (fun _ _ _ => 0) = physicalT2CorrectedSource Q P i y sites a c hw := by
  intro O A C V R u
  funext w
  cases w with
  | nil =>
    have h := physicalT2_firstInput A V (jetFlowLocalEncode (V.localReadout (infraredScale C.shell 0)))
    change PhysicalT2BulkHistory.input A V 0 = V at h
    change (PhysicalT2BulkHistory.input A V 0).value = _
    rw [h]
    exact (physicalT2_correctedEndpoint_nil_of_markedNorm Q P i y sites a c hw).1.symm
  | cons e es =>
    funext n α x
    change sourceRGRawAdd (sourceRGRawNormalize (1 + 0) (R (e,es))) (fun _ _ _ => 0) n α x = _
    simp [sourceRGRawAdd,sourceRGRawNormalize,R]

end TiltedIsing.Impl.RG.Packet3
