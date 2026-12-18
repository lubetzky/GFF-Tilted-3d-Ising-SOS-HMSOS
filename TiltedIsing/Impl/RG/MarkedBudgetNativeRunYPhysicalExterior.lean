-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYSignedExterior
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYSourceRecurrence
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOrderedExterior
import TiltedIsing.Impl.RG.DensityPhysicalTrimExterior
import TiltedIsing.Impl.RG.DensityUnitNormalizedTrim
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartInitialFieldBalance
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarNativeExterior
import all TiltedIsing.Impl.RG.DensityPhysicalUnitContact

/-! # Exterior fields on the physical receiving run -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The physical preparation preserves the exterior field at every depth.
The singleton uses the actual trim and local source contact. -/
theorem p8YPhysical_prepared_exteriorField_of_isMatched
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) (j : ℕ) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    ∀ v, SourceRGRawExteriorField (B.sourcePrepared j v) := by
  let B := (packet8NativeRunYPhysical T).toPrimitive
  let D := physicalKernelChart (movingNativeChart T.outer) false
  change ∀ v, SourceRGRawExteriorField (B.sourcePrepared j v)
  have hNil (k : ℕ) : SourceRGRawExteriorField (B.sourcePrepared k []) := by
    let K := D.input (B.state k).1 (B.state k).2
    change SourceRGRawExteriorField K.value
    exact ⟨K.antisymmetric, fun n α x h =>
      K.support n α (fun hb => h ((jetKernelOneStep_balanced_iff_charge α).mp hb.2.2)) x⟩
  induction j with
  | zero =>
    intro v
    cases v with
    | nil => exact hNil 0
    | cons e es =>
      change SourceRGRawExteriorField ((packet8NativeRunYPhysical T).toPrimitive.sourcePrepared 0 (e :: es))
      rw [packet8NativeRunYPhysical_prepared_zero T hT]
      exact ⟨fun n α x π => T.correctedSource_cons_comp e es α x π,
        fun n α x h => T.correctedSource_eq_zero_of_unbalanced (e :: es) α x
          (fun hb => h ((jetKernelOneStep_balanced_iff_charge α).mp hb))⟩
  | succ j ih =>
    intro v
    have hStep (l : SourceWord) := orderedField_normalize_exteriorField_of_incoming
      (B.paired j) (B.sourcePrepared j) ih l (T.prescription.normalization j)
    rcases v with _ | ⟨e, _ | ⟨f, fs⟩⟩
    · exact hNil (j+1)
    · let K := sourceRGRawNormalize (T.prescription.normalization j)
        (orderedField (B.paired j) (B.sourcePrepared j) [e])
      have hK := D.sourceR_exteriorField (j+1) e K (hStep [e])
      have hL := sourceLocal_exteriorField e (B.source (j+1) e)
      have hEq := p8YPhysicalPrepared_succ_singleton_of_isMatched T hT j e
      dsimp only at hEq
      rw [← KernelChart.sourceR_normalize] at hEq
      change B.sourcePrepared (j+1) [e] = sourceRGRawAdd (D.sourceR (j+1) e K)
        (sourceLocal e (B.source (j+1) e)) at hEq
      rw [hEq]
      exact ⟨fun n α x π => by simp only [sourceRGRawAdd, hK.1 n α x π, hL.1 n α x π, mul_add],
        fun n α x h => by simp only [sourceRGRawAdd, hK.2 n α x h, hL.2 n α x h, add_zero]⟩
    · change SourceRGRawExteriorField ((packet8NativeRunYPhysical T).toPrimitive.sourcePrepared
        (j+1) (e :: f :: fs))
      rw [p8YPhysicalPrepared_succ_multi_of_isMatched T hT j e f fs]
      exact hStep (e :: f :: fs)

/-- Both incoming words in the colour successor carry the exterior
sign and balanced charge on the same physical member. -/
theorem p8YIncoming_exteriorFields_of_isMatched_and_analytic
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) (j : ℕ)
    (hA : ∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let N : SourceWord → Raw := fun v n a x => T.signedLatticeReadout j n a x v.get
    ∀ v, SourceRGRawExteriorField (B.sourcePrepared j v) ∧ SourceRGRawExteriorField (N v) :=
  fun v => ⟨p8YPhysical_prepared_exteriorField_of_isMatched T hT j v,
    T.signedLatticeReadout_exteriorField_of_analytic j hA v.get⟩

end TiltedIsing.Impl.RG
