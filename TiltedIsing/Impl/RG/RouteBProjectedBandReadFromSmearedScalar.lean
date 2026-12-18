-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedBandReadEquivalence
public import TiltedIsing.Impl.RG.RouteBProjectedScalarBandRead
import all TiltedIsing.Impl.RG.CriticalFlowNativeSourceTranslation
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
import all TiltedIsing.Impl.RG.F54ReferenceRun
import all TiltedIsing.Impl.RG.MarkedBudgetItem5RouteB

/-! # Route B calibration from the two-profile scalar cancellation -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 Metric TiltedIsing.Impl.Height

/-- The connected scalar is invariant under the common translation of its
two marked sites. The pin leaves the first-minus-second displacement used
by the Item 5 kernel. -/
theorem packet8RouteB_connectedScalar_pair_eq_pinned {D : KernelChart}
    (Y : Item5PrescribedExpansion D) (j : ℕ)
    (hY : PhysicalT2SourceCovariant D.p (Y.toPrimitive.sourcePrepared j))
    (i t : Fin 3) (u v : Pt) :
    2 * connectedScalar (Y.toPrimitive.paired j) (Y.toPrimitive.sourcePrepared j)
      [(u,i),(v,t)] = p180Item5Kernel 1 Y j i t (u - v) := by
  let τ := selectedPatchFourierCoord u
  have hτ : selectedPatchFourierCoord τ = u := by
    ext <;> simp [τ, selectedPatchFourierCoord]
  have he := connectedScalar_translate_of_children (Y.toPrimitive.paired j)
    (Y.toPrimitive.sourcePrepared j) τ (physicalT2ShiftEdge τ) (hY τ)
    [(0,i),(v-u,t)] (by simp)
  simp only [List.map_cons, List.map_nil, physicalT2ShiftEdge, hτ, zero_add, sub_add_cancel] at he
  simp only [p180Item5Kernel, p180Item5Pair, Item5PrescribedExpansion.connectedOutput,
    show Fin.succ (0 : Fin 1) = (1 : Fin 2) from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, List.ofFn_succ, List.ofFn_zero, one_mul,
    neg_sub, sourceRGRawSector, dite_true, he]

/-- Absolute pinned differences and cancellation for independently smeared
anchors of nonzero mean suffice for H₆ on the chosen native trajectory. -/
theorem packet8RouteBProjectedBandReadAt_of_smearedScalar_nonzeroMean
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {ell r : ℝ}
    (hell : 0 < ell) (hr : r ≤ Real.pi) (hPoint : T.ShellPointwise) :
    let U := packet8NativeRunYPhysical T
    let Y := U.withoutLocalMass
    let v := ((ell : ℂ)^2)⁻¹
    (∀ j i t p u, HasSum (fun z : Pt => heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]) u →
      p180Item5Read v (U.routeBScale ell) j i t p u) →
    (∀ j, 0 < j →
      PhysicalT2SourceCovariant (physicalKernelChart (movingNativeChart T.outer) false).p
        (U.toPrimitive.sourcePrepared j) ∧
      PhysicalT2SourceCovariant (physicalKernelChart (movingNativeChart T.outer) false).p
        (Y.toPrimitive.sourcePrepared j)) →
    (∀ j, 0 < j → ∀ i t, Summable (fun z : Pt =>
      ‖p180Item5Kernel 1 U j i t z - p180Item5Kernel 1 Y j i t z‖)) →
    (∀ j, 0 < j → ∀ (i t : Fin 3) (A B : Pt → ℂ), RouteBBandProfile r A → RouteBBandProfile r B →
      (∑' z, A z) ≠ 0 → (∑' z, B z) ≠ 0 →
      (∑' q : Pt × Pt, A q.1 * B q.2 *
        (connectedScalar (U.toPrimitive.paired j) (U.toPrimitive.sourcePrepared j) [(q.1,i),(q.2,t)] -
         connectedScalar (Y.toPrimitive.paired j) (Y.toPrimitive.sourcePrepared j) [(q.1,i),(q.2,t)])) = 0) →
    Packet8RouteBProjectedBandReadAt T ell r := by
  intro U Y v hRead hCov hAbs hCancel
  refine ((packet8RouteBProjectedBandReadAt_iff_of_physicalRead T hell hPoint) hRead).2 ?_
  intro j hj i t p hp
  have hp' : ‖p‖ < r := by simpa only [mem_ball, dist_zero_right] using hp
  apply packet8RouteB_pinnedScalar_hasSum_zero_of_bandSmear_nonzeroMean hr p hp' _ (hAbs j hj i t)
  intro A B hA hB hMeanA hMeanB
  let E : Pt × Pt ≃ Pt × Pt :=
    { toFun := fun q => (q.1,q.1 + q.2)
      invFun := fun q => (q.1,q.2 - q.1)
      left_inv := by rintro ⟨u,v⟩; simp
      right_inv := by rintro ⟨u,v⟩; simp }
  have h := hCancel j hj i t A B hA hB hMeanA hMeanB
  rw [← E.tsum_eq] at h
  have hRow (q : Pt × Pt) :
      A q.1 * (p180Item5Kernel 1 U j i t (-q.2) - p180Item5Kernel 1 Y j i t (-q.2)) *
          B (q.1 + q.2) =
        2 * (A (E q).1 * B (E q).2 *
          (connectedScalar (U.toPrimitive.paired j) (U.toPrimitive.sourcePrepared j) [((E q).1,i),((E q).2,t)] -
           connectedScalar (Y.toPrimitive.paired j) (Y.toPrimitive.sourcePrepared j) [((E q).1,i),((E q).2,t)])) := by
    have hShift : (E q).1 - (E q).2 = -q.2 := by
      change q.1 - (q.1 + q.2) = -q.2
      abel
    rw [← hShift, ← packet8RouteB_connectedScalar_pair_eq_pinned U j (hCov j hj).1,
      ← packet8RouteB_connectedScalar_pair_eq_pinned Y j (hCov j hj).2]
    change _ * _ * B (E q).2 = _
    rw [show q.1 = (E q).1 from rfl]
    ring
  rw [tsum_congr hRow, tsum_mul_left, h, mul_zero]

/-- Absolute pinned differences and cancellation for independently smeared
anchors suffice for H₆ on the chosen native trajectory. -/
theorem packet8RouteBProjectedBandReadAt_of_smearedScalar
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {ell r : ℝ}
    (hell : 0 < ell) (hr : r ≤ Real.pi) (hPoint : T.ShellPointwise) :
    let U := packet8NativeRunYPhysical T
    let Y := U.withoutLocalMass
    let v := ((ell : ℂ)^2)⁻¹
    (∀ j i t p u, HasSum (fun z : Pt => heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]) u →
      p180Item5Read v (U.routeBScale ell) j i t p u) →
    (∀ j, 0 < j →
      PhysicalT2SourceCovariant (physicalKernelChart (movingNativeChart T.outer) false).p
        (U.toPrimitive.sourcePrepared j) ∧
      PhysicalT2SourceCovariant (physicalKernelChart (movingNativeChart T.outer) false).p
        (Y.toPrimitive.sourcePrepared j)) →
    (∀ j, 0 < j → ∀ i t, Summable (fun z : Pt =>
      ‖p180Item5Kernel 1 U j i t z - p180Item5Kernel 1 Y j i t z‖)) →
    (∀ j, 0 < j → ∀ (i t : Fin 3) (A B : Pt → ℂ), RouteBBandProfile r A → RouteBBandProfile r B →
      (∑' q : Pt × Pt, A q.1 * B q.2 *
        (connectedScalar (U.toPrimitive.paired j) (U.toPrimitive.sourcePrepared j) [(q.1,i),(q.2,t)] -
         connectedScalar (Y.toPrimitive.paired j) (Y.toPrimitive.sourcePrepared j) [(q.1,i),(q.2,t)])) = 0) →
    Packet8RouteBProjectedBandReadAt T ell r := by
  intro U Y v hRead hCov hAbs hCancel
  exact packet8RouteBProjectedBandReadAt_of_smearedScalar_nonzeroMean T hell hr hPoint hRead hCov hAbs
    (fun j hj i t A B hA hB _ _ => hCancel j hj i t A B hA hB)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
