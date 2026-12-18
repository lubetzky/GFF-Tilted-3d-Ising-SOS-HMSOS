-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionBilinear
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDerivative
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinear
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroProduction
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitOrdinaryExhaustion
import TiltedIsing.Impl.RG.DensityInitialContractions
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder

/-! # Signed Item 5 unit sources and the physical memory readout -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- A unit born at a positive shell has zero remainder up to that shell.
The ordinary prefix and prepared pairing are the original ones. -/
theorem withUnitSource_sourcePrefix_before_birth
    {D : KernelChart} (B : Item5PrimitivePrefix D) {k : ℕ} (hk : 0 < k)
    (e : CoefficientRgEdge) (a b : Fin 2) {j : ℕ} (hj : j ≤ k) :
    (B.withUnitSource k e a b).sourcePrefix j = 0 := by
  let U := B.withUnitSource k e a b
  let Z : Item5PrimitivePrefix D := { U with source := 0 }
  have hInit : Z.initial = 0 := by
    funext f n α x
    simp [Z, U, withUnitSource, hk.ne']
  have hState (n : ℕ) : U.state n = Z.state n := by
    have hOrd : U.ordinaryPrefix n = Z.ordinaryPrefix n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [ordinaryPrefix, ih]
        rfl
    unfold state
    rw [hOrd]
  have hSame (t : ℕ) (ht : t ≤ k) : U.sourcePrefix t = Z.sourcePrefix t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hs : U.source t = Z.source t := by
        funext f v w
        simp [U, Z, withUnitSource, (show t ≠ k by omega)]
      funext f
      simp only [sourcePrefix, hState t, ih (by omega), hs]
      rfl
  rw [show (B.withUnitSource k e a b).sourcePrefix j = Z.sourcePrefix j from hSame j hj]
  exact funext (Z.sourcePrefix_eq_zero_of_source_eq_zero hInit rfl j)

/-- The prepared singleton at its birth is the prescribed local unit.
At shell zero the unit comes from the endpoint with incoming ratio zero. -/
theorem withUnitSource_sourcePrepared_birth
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (k : ℕ) (e : CoefficientRgEdge) (a b : Fin 2) :
    (B.withUnitSource k e a b).sourcePrepared k [e] =
      sourceLocal e (fun u v => if u = a ∧ v = b then 1 else 0) := by
  cases k with
  | zero =>
    funext n α x
    have h : KernelChart.z ((B.withUnitSource 0 e a b).state 0).1 = 0 := hz
    simp only [sourcePrepared, KernelChart.sourceInput, sourceRGRawAdd,
      sourceRGRawNormalize, h, add_zero, one_pow, inv_one, one_mul, ne_eq,
      not_true_eq_false, false_and, ite_false, sourcePrefix]
    simp [withUnitSource]
  | succ k =>
    have hZero := B.withUnitSource_sourcePrefix_before_birth (Nat.zero_lt_succ k) e a b
      (j := k + 1) le_rfl
    funext n α x
    simp only [sourcePrepared, KernelChart.sourceInput, sourceRGRawAdd, sourceRGRawNormalize,
      hZero, Pi.zero_apply, mul_zero, zero_add, Nat.succ_ne_zero, ne_eq, not_false_eq_true,
      and_self, ite_true]
    simp [withUnitSource]

/-- Changing only the positive-source schedule leaves the input of the
ordinary shell unchanged. -/
theorem withUnitSource_sourcePrepared_nil
    {D : KernelChart} (B : Item5PrimitivePrefix D) (j k : ℕ)
    (e : CoefficientRgEdge) (a b : Fin 2) :
    (B.withUnitSource k e a b).sourcePrepared j [] = B.sourcePrepared j [] := by
  simp only [sourcePrepared, KernelChart.sourceInput, state, B.withUnitSource_ordinaryPrefix_eq]
  rfl

/-- Before the outgoing division, the Item 5 unit entry is the signed
marked contraction. The direct carry cancels at its own source anchor. -/
theorem unitMatrix_eq_markedContraction_readout
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (j k : ℕ) (e : CoefficientRgEdge) (a b u v : Fin 2) :
    let U := (B.withUnitSource k e a b).sourcePrepared j
    let C := sourceRGRawMarkedContraction (B.paired j) (U []) (U [e])
    let A : Fin 2 → JetLeg :=
      ![(jetBlackLabel u, JetMultiIndex.zero), (jetWhiteLabel v, JetMultiIndex.zero)]
    Summable (U [e] 2 A) → Summable (C 2 A) →
    B.unitMatrix j k e (u, v) (a, b) =
      sourceRGRawBilinearReadout C u v / (1 + B.outgoing j) := by
  intro U C A hU hC
  let P := B.withUnitSource k e a b
  change (P.bilinearRead j e u v - P.sourceCarry j e u v) / (1 + B.outgoing j) = _
  have hShift (K : Raw) :
      (∑' x : Fin 2 → Pt, K 2 A (fun i => x i + anchor e)) = ∑' x, K 2 A x :=
    (Equiv.addRight (fun _ : Fin 2 => anchor e)).tsum_eq _
  have hLeg : (fun i => ((![jetBlackLabel u, jetWhiteLabel v] : Fin 2 → Fin 4) i,
      JetMultiIndex.zero)) = A := by
    funext i
    fin_cases i <;> rfl
  rw [P.sourceCarry_eq_input_read j hz, bilinearRead, item5_bilinearSymbol_zero,
    item5_bilinearSymbol_zero, orderedField_singleton_eq_carry_add_marked, hLeg]
  change ((∑' x : Fin 2 → Pt, sourceRGRawAdd (U [e]) C 2 A (fun i => x i + anchor e)) -
    (∑' x : Fin 2 → Pt, (U [e]) 2 A (fun i => x i + anchor e))) / (1 + B.outgoing j) = _
  rw [hShift, hShift]
  change ((∑' x, (U [e] 2 A x + C 2 A x)) - (∑' x, U [e] 2 A x)) /
    (1 + B.outgoing j) = (∑' x, C 2 A x) / (1 + B.outgoing j)
  rw [hU.tsum_add hC, add_sub_cancel_left]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
