-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroCentered

import all TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroCentered
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep
import Mathlib.Tactic

/-! # The production positive-source baseline -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

private theorem allocate_eq_zero_of_positive {r : ℕ} (e : SourceWord) (he : e ≠ [])
    (U : SourceWord → Raw) (row : (Fin r → Raw) → ℂ)
    (hU : ∀ f, f ≠ [] → U f = 0) (hRow : ∀ K i, K i = 0 → row K = 0) :
    allocate e U row = 0 := by
  classical
  unfold allocate
  suffices h : ∀ owner : Fin e.length → Fin r, row (fun i => U (subword e owner i)) = 0 by
    simp only [h, mul_zero, Finset.sum_const_zero]
  intro owner
  obtain ⟨i, hi⟩ := exists_subword_ne_nil he owner
  exact hRow _ i (hU _ hi)

private theorem orderedField_eq_zero_of_positive {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (e : SourceWord) (he : e ≠ []) (hU : ∀ f, f ≠ [] → U f = 0) :
    orderedField g U e = 0 := by
  have hSelf (d : JetKernelOneStepCanonicalSelfIndex) :
      sourceRGRawColorContraction g 1 d.datum (fun _ => (0 : Raw)) = 0 :=
    sourceRGRawColorContraction_eq_zero_of_slot g d.datum _ 0 (by simp)
  have hBranch (k : ℕ) (d : JetKernelOneStepColorDatum (k + 2)) (n : ℕ)
      (a : Fin n → JetLeg) (x : Fin n → Pt) :
      allocate e U (fun K => sourceRGRawColorContraction g (k + 2) d K n a x) = 0 := by
    apply allocate_eq_zero_of_positive e he U _ hU
    intro K i hi
    rw [sourceRGRawColorContraction_eq_zero_of_slot g d K i (by simp [hi])]
    rfl
  funext n a x
  simp only [orderedField, hSelf, hBranch, hU _ he, Pi.zero_apply, mul_zero, tsum_zero, zero_add, add_zero]

private theorem connectedScalar_eq_zero_of_positive {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (e : SourceWord) (he : e ≠ []) (hU : ∀ f, f ≠ [] → U f = 0) :
    connectedScalar g U e = 0 := by
  unfold connectedScalar
  have h (k : ℕ) (d : SourceRGVacuumColorDatum (k + 1)) :
      allocate e U (fun K => sourceRGVacuumContraction g (k + 1) d K) = 0 := by
    apply allocate_eq_zero_of_positive e he U _ hU
    intro K i hi
    exact sourceRGVacuumContraction_eq_zero_of_slot g _ d K i hi
  simp only [he, false_and, ite_false, h, mul_zero, tsum_zero]

private theorem sourceR_zero (D : KernelChart) (k : ℕ) (e : CoefficientRgEdge) :
    D.sourceR k e 0 = 0 := by
  have h (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
      @sourceBilinearSpatialRemainder D.sampler D.shell k 0 m x = 0 := by
    unfold sourceBilinearSpatialRemainder
    have hRow (i : remainderOutput ⁻¹' {(m, x)}) :
        @remainderCoefficient D.sampler D.shell k 0 i.val = 0 := by
      rcases i with ⟨i, _⟩
      cases i <;> simp [remainderCoefficient, carried, taylorCoefficient]
    simp only [hRow, tsum_zero]
  have hB (a : Fin 2 → Fin 4) : bilinear e 0 a = 0 := by
    funext m x
    rfl
  funext n a x
  simp [KernelChart.sourceR, hB, liftBilinear, sourceRGRawSector, sourceRGRawAdd,
    sourceRGRawSub, sourceBilinearAlternating, jetKernelOneStepAlternating, h]

private theorem sourceInput_eq_zero_of_positive {D : KernelChart} {j : ℕ}
    (u : KernelState D j) (R : PosWord → Raw) (hR : ∀ f, R f = 0)
    (e : SourceWord) (he : e ≠ []) :
    D.sourceInput u R 0 e = 0 := by
  cases e with
  | nil => exact (he rfl).elim
  | cons f fs =>
    funext n a x
    simp [KernelChart.sourceInput, hR, sourceLocal_zero, sourceRGRawAdd, sourceRGRawNormalize]
    split <;> rfl

/-- Every production positive-source coefficient vanishes when both
the positive endpoint and the local source table vanish. -/
theorem Item5PrimitivePrefix.sourcePrefix_eq_zero_of_source_eq_zero {D : KernelChart}
    (B : Item5PrimitivePrefix D) (hInit : B.initial = 0) (hLocal : B.source = 0)
    (j : ℕ) (e : PosWord) :
    B.sourcePrefix j e = 0 := by
  induction j generalizing e with
  | zero => simp [Item5PrimitivePrefix.sourcePrefix, hInit]
  | succ j ih =>
    have hU : ∀ f, f ≠ [] → D.sourceInput (B.state j) (B.sourcePrefix j) 0 f = 0 :=
      sourceInput_eq_zero_of_positive _ _ ih
    simp only [Item5PrimitivePrefix.sourcePrefix, hLocal, Pi.zero_apply,
      orderedField_eq_zero_of_positive _ _ _ (List.cons_ne_nil _ _) hU,
      sourceR_zero, ite_self]

/-- The production scalar, remainder and bilinear vanish on the same
zero-source baseline. The unit insertion is a separate query. -/
theorem Item5PrimitivePrefix.production_eq_zero_of_source_eq_zero {D : KernelChart}
    (B : Item5PrimitivePrefix D) (hInit : B.initial = 0) (hLocal : B.source = 0) (j : ℕ) :
    (∀ e, Item5Observation.production B j (.scalar e) = 0) ∧
    (∀ e n a x, Item5Observation.production B j (.remainder e n a x) = 0) ∧
    (∀ e v w, Item5Observation.production B j (.bilinear e v w) = 0) := by
  have hU : ∀ f, f ≠ [] → B.sourcePrepared j f = 0 := by
    simpa only [Item5PrimitivePrefix.sourcePrepared, hLocal, Pi.zero_apply] using
      sourceInput_eq_zero_of_positive (B.state j) (B.sourcePrefix j)
        (B.sourcePrefix_eq_zero_of_source_eq_zero hInit hLocal j)
  constructor
  · intro e
    exact connectedScalar_eq_zero_of_positive _ _ _ (List.cons_ne_nil _ _) hU
  constructor
  · intro e n a x
    simp [Item5Observation.production, B.sourcePrefix_eq_zero_of_source_eq_zero hInit hLocal]
  · intro e v w
    simp [Item5Observation.production, Item5PrimitivePrefix.bilinearIncrement,
      Item5PrimitivePrefix.bilinearRead, Item5PrimitivePrefix.sourceCarry, hInit, hLocal,
      orderedField_eq_zero_of_positive _ _ _ (List.cons_ne_nil _ _) hU,
      item5_bilinearSymbol_zero]

end TiltedIsing.Impl.RG.Packet3
