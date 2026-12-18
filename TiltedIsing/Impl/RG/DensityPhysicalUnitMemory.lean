-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityUnitTrim
public import TiltedIsing.Impl.RG.CoefficientRgSourceFlowMemory
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredCarry
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceTrim

/-! # Positive-lag physical unit memory -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem sourceR_zeroDerivative (D : KernelChart) (j : ℕ) (e : CoefficientRgEdge)
    (K : Raw) (a : Fin 2 → Fin 4) (x : Fin 2 → Pt) :
    D.sourceR j e K 2 (fun i => (a i, JetMultiIndex.zero)) x = 0 := by
  let _ : JetSamplingKernel := D.sampler
  have hTrim (a' : Fin 2 → Fin 4) (x' : Fin 2 → Pt) :
      sourceBilinearSpatialRemainder D.shell j (bilinear e K a')
        (fun _ => JetMultiIndex.zero) x' = 0 :=
    item5_sourceTrim_zeroWord D.shell j (bilinear e K a') x'
  have hAlt (y : Fin 2 → Pt) :
      sourceBilinearAlternating (fun b => sourceBilinearSpatialRemainder D.shell j
        (bilinear e K b)) a (fun _ => JetMultiIndex.zero) y = 0 := by
    simp [sourceBilinearAlternating, jetKernelOneStepAlternating, Function.comp_def, hTrim]
  unfold KernelChart.sourceR
  simp only [sourceRGRawAdd, sourceRGRawSub, liftBilinear, sourceRGRawSector, dite_true,
    bilinear, hAlt, zero_sub]
  rw [show (fun i => (x i - anchor e) + anchor e) = x by
    funext i
    exact sub_add_cancel _ _, add_neg_cancel]

/-- A positive-lag prepared singleton has only its trimmed remainder.
Its entire degree-two zero-derivative row vanishes before contraction. -/
theorem Item5PrimitivePrefix.withUnitSource_sourcePrepared_zeroDerivative_of_lt
    {D : KernelChart} (B : Item5PrimitivePrefix D) {j k : ℕ} (hk : k < j)
    (e : CoefficientRgEdge) (a b : Fin 2) (c : Fin 2 → Fin 4) (x : Fin 2 → Pt) :
    (B.withUnitSource k e a b).sourcePrepared j [e] 2
      (fun i => (c i, JetMultiIndex.zero)) x = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk)
  rw [B.withUnitSource_sourcePrepared_succ_after_birth (Nat.lt_succ_iff.mp hk) e a b]
  change (1 + (B.history (t + 1)).2)⁻¹ ^ (2 / 2 : ℕ) *
    D.sourceR (t + 1) e (orderedField ((B.withUnitSource k e a b).paired t)
      ((B.withUnitSource k e a b).sourcePrepared t) [e]) 2
      (fun i => (c i, JetMultiIndex.zero)) x = 0
  rw [sourceR_zeroDerivative, mul_zero]

/-- At positive lag the unit entry reads the signed marked contraction
in outgoing units. The incoming Taylor-trimmed singleton has zero local read. -/
theorem Item5PrimitivePrefix.unitMatrix_eq_markedContraction_readout_of_lt
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    {j k : ℕ} (hk : k < j) (e : CoefficientRgEdge) (a b u v : Fin 2) :
    let U := (B.withUnitSource k e a b).sourcePrepared j
    let C := sourceRGRawMarkedContraction (B.paired j) (U []) (U [e])
    let A : Fin 2 → JetLeg :=
      ![(jetBlackLabel u, JetMultiIndex.zero), (jetWhiteLabel v, JetMultiIndex.zero)]
    Summable (C 2 A) →
    B.unitMatrix j k e (u, v) (a, b) =
      sourceRGRawBilinearReadout C u v / (1 + B.outgoing j) := by
  intro U C A hC
  refine B.unitMatrix_eq_markedContraction_readout hz j k e a b u v ?_ hC
  have hA : (fun i => ((![jetBlackLabel u, jetWhiteLabel v] : Fin 2 → Fin 4) i,
      JetMultiIndex.zero)) = A := by
    funext i
    fin_cases i <;> rfl
  refine (summable_zero : Summable (fun _ : Fin 2 → Pt => (0 : ℂ))).congr ?_
  intro x
  exact (B.withUnitSource_sourcePrepared_zeroDerivative_of_lt hk e a b _ x).symm.trans
    (congrArg (fun legs => U [e] 2 legs x) hA)

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG

open Packet3

/-- A remainder trajectory for the Item 5 unit insertion gives the
positive-lag physical entry once the block maps agree with its birth,
one-shell transfers and outgoing read. -/
theorem packet8_physicalMemory_eq_unitMatrix_of_remainderTransport
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) SourceRGRawSourceSpace)
    (k : ℕ) (e : CoefficientRgEdge) (a b : Fin 2)
    (v : ℕ → SourceRGRawSourceSpace) :
    let unit (a' b' : Fin 2) : ℂ := if (a', b') = (a, b) then 1 else 0
    let P := B.withUnitSource k e a b
    let C j := sourceRGRawMarkedContraction (B.paired j) (P.sourcePrepared j [])
      (P.sourcePrepared j [e])
    v (k + 1) = S.c k unit →
    (∀ j, k < j → v (j + 1) = S.t j (v j)) →
    (∀ j, k < j → S.b j (v j) =
      (1 + B.outgoing j)⁻¹ • sourceRGRawBilinearReadout (C j)) →
    (∀ j, k < j → ∀ u w : Fin 2, Summable (C j 2
      ![(jetBlackLabel u, JetMultiIndex.zero), (jetWhiteLabel w, JetMultiIndex.zero)])) →
    ∀ j, k < j → ∀ u w, S.memory j k unit u w = B.unitMatrix j k e (u, w) (a, b) := by
  intro unit P C hBirth hStep hRead hMass j hj u w
  have hProp (n : ℕ) :
      sourceFlowPropagator S.t (k + 1) n (S.c k unit) = v (k + 1 + n) := by
    induction n with
    | zero => simpa [sourceFlowPropagator] using hBirth.symm
    | succ n ih =>
      rw [sourceFlowPropagator_succ, ContinuousLinearMap.comp_apply, ih,
        ← hStep (k + 1 + n) (by omega)]
      rfl
  have hj' : k + 1 + (j - (k + 1)) = j := by omega
  rw [SourceFlowBlocks.memory, ite_eq_left hj, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hProp, hj', hRead j hj,
    B.unitMatrix_eq_markedContraction_readout_of_lt hz hj e a b u w (hMass j hj u w)]
  simp [C, P, div_eq_mul_inv, mul_comm]

end TiltedIsing.Impl.RG
