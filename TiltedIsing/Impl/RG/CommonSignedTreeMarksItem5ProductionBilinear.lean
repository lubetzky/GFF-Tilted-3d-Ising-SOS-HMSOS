-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitColumn

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceTrim
import Mathlib.Tactic

/-! # The positive-source observation on the untruncated prefix

The source-relative bilinear is read at zero momentum. The direct carry
comes from the actual endpoint at shell zero and from the prescribed local
insertion thereafter. See §5.5.1 [`sec:bulk-sources`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The fixed trim leaves no zero-jet singleton coefficient anywhere in
the spatial representative. -/
theorem KernelChart.item5_sourceR_zero_bilinear (D : KernelChart)
    (k : ℕ) (e : CoefficientRgEdge) (K : Raw) (a : Fin 2 → Fin 4) (x : Fin 2 → Pt) :
    D.sourceR k e K 2 (fun i => (a i, JetMultiIndex.zero)) x = 0 := by
  let _ : JetSamplingKernel := D.sampler
  simp only [KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub, liftBilinear, sourceRGRawSector,
    dite_true, bilinear, sub_add_cancel, sourceBilinearAlternating, jetKernelOneStepAlternating,
    Function.comp_apply, item5_sourceTrim_zeroWord, mul_zero, Finset.sum_const_zero,
    zero_sub, add_neg_cancel]

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The prepared singleton has precisely the prescribed local zero-jet
coefficient at every positive shell. -/
theorem sourcePrepared_succ_zero_bilinear (B : Item5PrimitivePrefix D) (j : ℕ)
    (e : CoefficientRgEdge) (a : Fin 2 → Fin 4) (x : Fin 2 → Pt) :
    B.sourcePrepared (j + 1) [e] 2 (fun i => (a i, JetMultiIndex.zero)) x =
      sourceLocal e (B.source (j + 1) e) 2 (fun i => (a i, JetMultiIndex.zero)) x := by
  simp only [sourcePrepared, KernelChart.sourceInput, sourceRGRawAdd, sourceRGRawNormalize,
    Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_self, ite_true, sourcePrefix]
  rw [D.item5_sourceR_zero_bilinear, mul_zero, zero_add]

/-- On the untruncated prefix the coefficient designated as the direct
carry is exactly the read of the identity part of the step. -/
theorem sourceCarry_eq_input_read (B : Item5PrimitivePrefix D) (j : ℕ)
    (hz : (B.history 0).2 = 0) (e : CoefficientRgEdge) (v w : Fin 2) :
    B.sourceCarry j e v w =
      sourceBilinearSymbol ![jetBlackLabel v, jetWhiteLabel w]
        (bilinear e (B.sourcePrepared j [e]) ![jetBlackLabel v, jetWhiteLabel w]) 0 := by
  cases j with
  | zero =>
    have h : KernelChart.z (B.state 0).1 = 0 := hz
    have hinput : B.sourcePrepared 0 [e] = B.initial (e, []) := by
      funext n a x
      simp only [sourcePrepared, KernelChart.sourceInput, sourceRGRawAdd,
        sourceRGRawNormalize, h, add_zero, inv_one, one_pow, one_mul, ne_eq,
        not_true_eq_false, false_and, ite_false, sourcePrefix]
    simp only [sourceCarry, ite_true, hinput]
  | succ j =>
    rw [item5_bilinearSymbol_zero]
    simp_rw [sourcePrepared_succ_zero_bilinear]
    rw [← item5_bilinearSymbol_zero, item5_sourceLocal_read]
    simp only [sourceCarry, Nat.succ_ne_zero, ite_false]

end Item5PrimitivePrefix

namespace Item5PrescribedExpansion

variable {D : KernelChart}

/-- On production histories the singleton coefficient uses the chart's
actual read and the divisor from the zero-source prefix. -/
theorem ofExpansion_positiveBeta_singleton (X : Item5Expansion D) (ref : ReferenceScalar)
    (hz : ∀ j, 1 + (X.history j).2 ≠ 0) (j : ℕ) (e : CoefficientRgEdge) :
    (ofExpansion X ref).positiveBeta j [e] =
      sourceLocal e (fun v w =>
        (D.sourceRead (X.state j).1
          (D.sourceInput (X.state j) (D.sourcePrefix X.state X.initial X.source j) (X.source j))
          e ![jetBlackLabel v, jetWhiteLabel w] -
          (Item5PrimitivePrefix.ofExpansion X ref).sourceCarry j e v w) /
            (1 + X.outgoingRatio ref j)) := by
  rw [positiveBeta, ofExpansion_toPrimitive X ref hz]
  change sourceLocal e (fun v w =>
    ((Item5PrimitivePrefix.ofExpansion X ref).bilinearRead j e v w -
      (Item5PrimitivePrefix.ofExpansion X ref).sourceCarry j e v w) /
        (1 + X.outgoingRatio ref j)) = _
  simp_rw [Item5PrimitivePrefix.ofExpansion_bilinearRead]

/-- No higher positive source order contributes a retained local term. -/
theorem positiveBeta_cons_cons (X : Item5PrescribedExpansion D) (j : ℕ)
    (e f : CoefficientRgEdge) (es : SourceWord) :
    X.positiveBeta j (e :: f :: es) = fun _ _ _ => 0 := rfl

/-- The prescribed production matrix uses the same independent ordinary
history as the corresponding bilinear read. -/
noncomputable def unitMatrix (X : Item5PrescribedExpansion D) (j k : ℕ)
    (e : CoefficientRgEdge) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  X.toPrimitive.unitMatrix j k e

/-- Specialization of the independent old-unit and outgoing tables gives
the production entry in the one-source recursion. -/
theorem ofExpansion_unitMatrix_apply (X : Item5Expansion D) (ref : ReferenceScalar)
    (hz : ∀ j, 1 + (X.history j).2 ≠ 0) (j k : ℕ) (e : CoefficientRgEdge) (v w v' w' : Fin 2) :
    (ofExpansion X ref).unitMatrix j k e (v', w') (v, w) =
      X.oneSourceRecursion ref j k e v w v' w' := by
  rw [unitMatrix, ofExpansion_toPrimitive X ref hz]
  exact Item5PrimitivePrefix.ofExpansion_unitMatrix_apply X ref j k e v w v' w'

end Item5PrescribedExpansion

end TiltedIsing.Impl.RG.Packet3
