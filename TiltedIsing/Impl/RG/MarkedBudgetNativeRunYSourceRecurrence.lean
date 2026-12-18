-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource

/-! # Physical Y source-word successor identities -/

@[expose] public section

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ}
variable {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
variable {w : LiquidHoneycombWeights}
variable (T : Packet8NativeTrajectoryAt hb hx w d)

/-- A physical Y child with at least two source labels keeps the complete
normalized `orderedField` recursion. In particular its self and branching
terms remain present at every field degree. -/
theorem p8YPhysicalPrepared_succ_multi_of_isMatched
    (hT : T.IsMatched) (j : ℕ) (e f : CoefficientRgEdge) (fs : SourceWord) :
    let P := (packet8NativeRunYPhysical T).toPrimitive
    P.sourcePrepared (j+1) (e :: f :: fs) =
      sourceRGRawNormalize (T.prescription.normalization j)
        (orderedField (P.paired j) (P.sourcePrepared j) (e :: f :: fs)) := by
  intro P
  let Y := packet8NativeRunYPhysical T
  change Y.toPrimitive.sourcePrepared (j+1) (e :: f :: fs) =
    sourceRGRawNormalize (T.prescription.normalization j)
      (orderedField (Y.toPrimitive.paired j) (Y.toPrimitive.sourcePrepared j)
        (e :: f :: fs))
  have hstate : P.state (j+1) =
      PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated (j+1) :=
    (p8YPhysical_state_of_isMatched T hT (j+1)).1
  have hdivP : 1 + KernelChart.z (P.state (j+1)).1 = T.prescription.normalization j := by
    rw [hstate, T.nativeState_ratio_eq hT (j+1), T.prescription_normalization_eq]
  let ref : ReferenceScalar := fun k _ _ => Y.outgoing k
  have hrepr : Y = Item5PrescribedExpansion.ofExpansion Y.toItem5Expansion ref := rfl
  have hdiv : 1 + KernelChart.z
      ((Item5PrimitivePrefix.ofExpansion Y.toItem5Expansion ref).state (j+1)).1 =
        T.prescription.normalization j := by
    rw [← Item5PrescribedExpansion.ofExpansion_toPrimitive Y.toItem5Expansion ref
      (packet8NativeRunYPhysical_nonzeroIncomingDivisors_of_isMatched T hT)]
    exact hdivP
  rw [hrepr, Item5PrescribedExpansion.ofExpansion_toPrimitive Y.toItem5Expansion ref
    (packet8NativeRunYPhysical_nonzeroIncomingDivisors_of_isMatched T hT)]
  simp only [Item5PrimitivePrefix.sourcePrepared, Item5PrimitivePrefix.sourcePrefix,
    KernelChart.sourceInput]
  simp only [List.cons_ne_nil, and_false, ite_false]
  rw [hdiv]
  funext n a x
  simp only [sourceRGRawAdd, add_zero]

/-- A physical Y singleton uses the trim and then restores the generated
contact once. This is the singleton branch of the signed all-order recursion. -/
theorem p8YPhysicalPrepared_succ_singleton_of_isMatched
    (hT : T.IsMatched) (j : ℕ) (e : CoefficientRgEdge) :
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let P := (packet8NativeRunYPhysical T).toPrimitive
    P.sourcePrepared (j+1) [e] =
      sourceRGRawAdd
        (sourceRGRawNormalize (T.prescription.normalization j)
          (D.sourceR (j+1) e (orderedField (P.paired j) (P.sourcePrepared j) [e])))
        (sourceLocal e (P.source (j+1) e)) := by
  intro D P
  let Y := packet8NativeRunYPhysical T
  change Y.toPrimitive.sourcePrepared (j+1) [e] =
    sourceRGRawAdd
      (sourceRGRawNormalize (T.prescription.normalization j)
        (D.sourceR (j+1) e (orderedField (Y.toPrimitive.paired j)
          (Y.toPrimitive.sourcePrepared j) [e])))
      (sourceLocal e (Y.toPrimitive.source (j+1) e))
  have hstate : P.state (j+1) =
      PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated (j+1) :=
    (p8YPhysical_state_of_isMatched T hT (j+1)).1
  have hdivP : 1 + KernelChart.z (P.state (j+1)).1 = T.prescription.normalization j := by
    rw [hstate, T.nativeState_ratio_eq hT (j+1), T.prescription_normalization_eq]
  let ref : ReferenceScalar := fun k _ _ => Y.outgoing k
  have hrepr : Y = Item5PrescribedExpansion.ofExpansion Y.toItem5Expansion ref := rfl
  have hdiv : 1 + KernelChart.z
      ((Item5PrimitivePrefix.ofExpansion Y.toItem5Expansion ref).state (j+1)).1 =
        T.prescription.normalization j := by
    rw [← Item5PrescribedExpansion.ofExpansion_toPrimitive Y.toItem5Expansion ref
      (packet8NativeRunYPhysical_nonzeroIncomingDivisors_of_isMatched T hT)]
    exact hdivP
  rw [hrepr, Item5PrescribedExpansion.ofExpansion_toPrimitive Y.toItem5Expansion ref
    (packet8NativeRunYPhysical_nonzeroIncomingDivisors_of_isMatched T hT)]
  simp only [Item5PrimitivePrefix.sourcePrepared, Item5PrimitivePrefix.sourcePrefix,
    KernelChart.sourceInput]
  simp only [ite_true]
  rw [hdiv]
  rfl

/-- The singleton trim separates into the untrimmed term and its signed
 remainder, while retaining the regenerated contact. -/
theorem p8YPhysicalPrepared_succ_singleton_trim_of_isMatched
    (hT : T.IsMatched) (j : ℕ) (e : CoefficientRgEdge) :
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let P := (packet8NativeRunYPhysical T).toPrimitive
    let W := orderedField (P.paired j) (P.sourcePrepared j) [e]
    P.sourcePrepared (j+1) [e] =
      sourceRGRawAdd
        (sourceRGRawAdd
          (sourceRGRawNormalize (T.prescription.normalization j) W)
          (sourceRGRawNormalize (T.prescription.normalization j)
            (sourceRGRawSub (D.sourceR (j+1) e W) W)) )
        (sourceLocal e (P.source (j+1) e)) := by
  intro D P W
  rw [p8YPhysicalPrepared_succ_singleton_of_isMatched T hT j e]
  funext n a x
  simp only [sourceRGRawAdd, sourceRGRawNormalize, sourceRGRawSub]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
