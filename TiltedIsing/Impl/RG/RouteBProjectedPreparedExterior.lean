-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysicalExterior
public import TiltedIsing.Impl.RG.RouteBLocalMassProjection
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOrderedExterior
import TiltedIsing.Impl.RG.DensityPhysicalTrimExterior
import TiltedIsing.Impl.RG.DensityUnitNormalizedTrim
import all TiltedIsing.Impl.RG.DensityPhysicalUnitContact

/-! # Exterior support on the projected physical recursion -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun

/-- Both physical runs preserve the exterior sign and balance when the
same initial fields are prepared with their respective local tables. -/
theorem packet8RouteBProjected_preparedExterior_of_isMatched
    {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) (j : ℕ) :
    let X := packet8NativeRunYPhysical T
    (∀ v, SourceRGRawExteriorField (X.toPrimitive.sourcePrepared j v)) ∧
    (∀ v, SourceRGRawExteriorField (X.withoutLocalMass.toPrimitive.sourcePrepared j v)) := by
  intro X
  refine ⟨p8YPhysical_prepared_exteriorField_of_isMatched T hT j, ?_⟩
  let D := physicalKernelChart (movingNativeChart T.outer) false
  let B := X.withoutLocalMass.toPrimitive
  change ∀ v, SourceRGRawExteriorField (B.sourcePrepared j v)
  have hNil (k : ℕ) : SourceRGRawExteriorField (B.sourcePrepared k []) := by
    let K := D.input (B.state k).1 (B.state k).2
    change SourceRGRawExteriorField K.value
    exact ⟨K.antisymmetric, fun n α x h =>
      K.support n α (fun hb => h ((jetKernelOneStep_balanced_iff_charge α).mp hb.2.2)) x⟩
  induction j with
  | zero =>
    intro w
    have hZero : B.sourcePrepared 0 w = X.toPrimitive.sourcePrepared 0 w := by
      cases w <;> rfl
    rw [hZero]
    exact p8YPhysical_prepared_exteriorField_of_isMatched T hT 0 w
  | succ j ih =>
    intro w
    let ζ := 1 + KernelChart.z (B.state (j + 1)).1
    let O (w : SourceWord) := orderedField (B.paired j) (B.sourcePrepared j) w
    have hStep (w : SourceWord) := orderedField_normalize_exteriorField_of_incoming
      (B.paired j) (B.sourcePrepared j) ih w ζ
    rcases w with _ | ⟨e, _ | ⟨f, fs⟩⟩
    · exact hNil (j + 1)
    · have hEq : B.sourcePrepared (j + 1) [e] =
          sourceRGRawAdd (sourceRGRawNormalize ζ (D.sourceR (j + 1) e (O [e])))
            (sourceLocal e (B.source (j + 1) e)) := by
        simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
          Item5PrimitivePrefix.sourcePrefix, Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_self,
          ite_true, ζ, O, D]
      rw [← KernelChart.sourceR_normalize] at hEq
      rw [hEq]
      have hR := D.sourceR_exteriorField (j + 1) e (sourceRGRawNormalize ζ (O [e])) (hStep [e])
      have hL := sourceLocal_exteriorField e (B.source (j + 1) e)
      exact ⟨fun n a x π => by simp only [sourceRGRawAdd, hR.1 n a x π, hL.1 n a x π, mul_add],
        fun n a x h => by simp only [sourceRGRawAdd, hR.2 n a x h, hL.2 n a x h, add_zero]⟩
    · have hEq : B.sourcePrepared (j + 1) (e :: f :: fs) =
          sourceRGRawNormalize ζ (O (e :: f :: fs)) := by
        simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
          Item5PrimitivePrefix.sourcePrefix, List.cons_ne_nil, and_false, ite_false,
          ζ, O]
        funext n a x
        simp only [sourceRGRawAdd, add_zero]
      rw [hEq]
      exact hStep (e :: f :: fs)

end TiltedIsing.Impl.RG
