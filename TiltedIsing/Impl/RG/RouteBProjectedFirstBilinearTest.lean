-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedFirstAbsoluteRows
public import TiltedIsing.Impl.RG.RouteBProjectedTrimJointRows
public import TiltedIsing.Impl.RG.RouteBProjectedLocalJointCancellation
import TiltedIsing.Impl.RG.SelectedPairSourceTranslation

/-! # Smeared shell-one singleton comparison in the bilinear sector -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 MeasureTheory
open scoped BigOperators

/-- The first singleton agrees on all bilinear low tests, including slope
jets, from the shell-zero ordered field's pinned bilinear mass. -/
theorem packet8RouteBProjected_firstBilinearTest_of_originMass :
    ∃ κ₀ > (0 : ℝ), ∀ {F : Family} {β x y d : ℝ}
      {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
      (T : Packet8NativeTrajectoryAt hb hx w d), T.IsMatched →
      ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ → ∀ t : Fin 3,
      let G := movingNativeChart T.outer
      let Y := packet8NativeRunYPhysical T
      let U := orderedField (Y.toPrimitive.paired 0) (Y.toPrimitive.sourcePrepared 0)
      sourceBilinearMass κ (infraredScale (physicalNativeShellChart G).shell 0)
        (bilinear (0,t) (U [(0,t)])) < ⊤ →
      ∀ (r R : ℝ) (A : Pt → ℂ), RouteBBandProfile r A →
        r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8 →
      RouteBTestedEq R {q | momentumNorm ((movingNativeChart T.native).A (q.re, q.im)) ≤
          2 * infraredScale (movingNativeChart T.native).shell 0} 2
        (routeBSmear₁ A t (Y.toPrimitive.sourcePrepared 1))
        (routeBSmear₁ A t (Y.withoutLocalMass.toPrimitive.sourcePrepared 1)) := by
  obtain ⟨κ₀, hκ₀, hTrim⟩ := packet8RouteB_joint_trimmed_singleton_lowTest_of_bilinearMass
  refine ⟨κ₀, hκ₀, ?_⟩
  intro F β x y d hb hx w T hT κ hκ hcap t G Y U hMass r R A hA hr φ hs
  let D := physicalKernelChart G false
  have hCov : PhysicalT2SourceCovariant D.p (Y.toPrimitive.sourcePrepared 0) := by
    intro z word n a x
    cases word with
    | nil =>
      simp only [List.map_nil, Y, packet8NativeRunYPhysical_prepared_zero T hT]
      exact T.compensated.translate n a x z
    | cons e es =>
      simp only [List.map_cons, Y, packet8NativeRunYPhysical_prepared_zero T hT]
      exact packet8NativeCorrectedSource_translate_intrinsic T (e :: es) n a x z
  let X := Y.toPrimitive
  let X' := Y.withoutLocalMass.toPrimitive
  let row (P : Item5PrimitivePrefix D) (a : Fin 2 → JetLeg)
      (q : Pt × (Fin 2 → Pt)) :=
    A q.1 * P.sourcePrepared 1 [(q.1,t)] 2 a q.2 *
      ∏ i, φ.jetValue i (a i) (q.2 i)
  have hLocal (a : Fin 2 → JetLeg) :
      Summable (fun q : Pt × (Fin 2 → Pt) =>
        ‖sourceLocal (q.1,t) (Y.source 1 (q.1,t)) 2 a q.2 *
          (A q.1 * ∏ i, φ.jetValue i (a i) (q.2 i))‖) := by
    by_cases h : (fun i => (a i).2) = fun _ => JetMultiIndex.zero
    · have ha : a = fun i => (![(a 0).1, (a 1).1] i, JetMultiIndex.zero) := by
        funext i
        refine Prod.ext ?_ (congrFun h i)
        fin_cases i <;> rfl
      rw [ha]
      exact routeB_sourceLocal_weighted_absolute_exchange
        (fun z => (z,t)) (fun z => Y.source 1 (z,t)) _ A
        (fun x => ∏ i, φ.jetValue i (![(a 0).1, (a 1).1] i, JetMultiIndex.zero) (x i))
        (packet8RouteBProjected_firstLocalAnchor_norm_summable T t A hA.1 φ (a 0).1 (a 1).1)
    · have hz (q : Pt × (Fin 2 → Pt)) :
          sourceLocal (q.1,t) (Y.source 1 (q.1,t)) 2 a q.2 = 0 :=
        item5_sourceLocal_eq_zero_of_unsupported _ _ _ _ (fun e => h e.1)
      simp only [hz, zero_mul, norm_zero, summable_zero]
  have hFull (a : Fin 2 → JetLeg) : Summable fun q => ‖row X a q‖ := by
    have h := hTrim G hκ hcap U (hCov.orderedField _) 0 t hMass A hA.1
      (1 + KernelChart.z (X.state 1).1) R (fun i => (a i).1) (fun i => (a i).2) φ
    have hSum := h.of_norm.add (hLocal a).of_norm
    apply (hSum.congr ?_).norm
    intro q
    have hPrep : X.sourcePrepared 1 [(q.1,t)] =
        sourceRGRawAdd (sourceRGRawNormalize (1 + KernelChart.z (X.state 1).1)
          (D.sourceR 1 (q.1,t) (U [(q.1,t)]))) (sourceLocal (q.1,t) (Y.source 1 (q.1,t))) := by
      rfl
    change _ = A q.1 * X.sourcePrepared 1 [(q.1,t)] 2 a q.2 *
      ∏ i, φ.jetValue i (a i) (q.2 i)
    rw [hPrep]
    simp only [sourceRGRawAdd]
    ring
  have hDiff (a : Fin 2 → JetLeg) : HasSum (fun q => row X a q - row X' a q) 0 := by
    have hRow (q : Pt × (Fin 2 → Pt)) :
        row X a q - row X' a q =
          sourceLocal (q.1,t) (fun v u => if v = u then 0 else Y.source 1 (q.1,t) v u)
            2 a q.2 * (A q.1 * ∏ i, φ.jetValue i (a i) (q.2 i)) := by
      have h := congrFun (congrFun (congrFun
        (Y.sourcePrepared_one_sub_withoutLocalMass_singleton (q.1,t)) 2) a) q.2
      simp only [sourceRGRawSub, ← item5_sourceLocal_sub] at h
      have hTable : (fun v u => Y.source 1 (q.1,t) v u -
          (if v = u then Y.source 1 (q.1,t) v u else 0)) =
          (fun v u => if v = u then 0 else Y.source 1 (q.1,t) v u) := by
        funext v u
        by_cases he : v = u <;> simp [he]
      rw [hTable] at h
      simp only [row, ← sub_mul, ← mul_sub]
      change A q.1 * (X.sourcePrepared 1 [(q.1,t)] 2 a q.2 -
        X'.sourcePrepared 1 [(q.1,t)] 2 a q.2) * _ = _
      rw [h]
      ring
    simp_rw [hRow]
    by_cases h : (fun i => (a i).2) = fun _ => JetMultiIndex.zero
    · have ha : a = fun i => (![(a 0).1, (a 1).1] i, JetMultiIndex.zero) := by
        funext i
        refine Prod.ext ?_ (congrFun h i)
        fin_cases i <;> rfl
      have he (i : Fin 2) : (![ (a 0).1, (a 1).1] i, JetMultiIndex.zero) = a i :=
        (congrFun ha i).symm
      simpa only [he, Nat.zero_add, Y] using
        packet8RouteBProjected_localRow_joint_hasSum_zero T 0 t (a 0).1 (a 1).1
          r R A hA hr φ (fun i => hs i _)
    · have hz (q : Pt × (Fin 2 → Pt)) :
          sourceLocal (q.1,t) (fun v u => if v = u then 0 else Y.source 1 (q.1,t) v u)
            2 a q.2 = 0 :=
        item5_sourceLocal_eq_zero_of_unsupported _ _ _ _ (fun e => h e.1)
      simp only [hz, zero_mul, hasSum_zero]
  have hProjected (a : Fin 2 → JetLeg) : Summable (row X' a) := by
    simpa only [sub_sub_cancel] using (hFull a).of_norm.sub (hDiff a).summable
  have hSmear (P : Item5PrimitivePrefix D) (a : Fin 2 → JetLeg)
      (hP : Summable (row P a)) :
      let f := fun x => routeBSmear₁ A t (P.sourcePrepared 1) 2 a x *
        ∏ i, φ.jetValue i (a i) (x i)
      Summable f ∧ (∑' x, f x) = ∑' q, row P a q := by
    intro f
    have hf (x : Fin 2 → Pt) : f x = ∑' z, row P a (z,x) := by
      simp only [f, routeBSmear₁, row, tsum_mul_right]
    refine ⟨hP.prod_symm.prod.congr (fun x => (hf x).symm), ?_⟩
    simp_rw [hf]
    exact hP.prod_symm.tsum_prod.symm.trans
      ((Equiv.prodComm (Fin 2 → Pt) Pt).tsum_eq (row P a))
  refine ⟨fun a => (hSmear X a (hFull a).of_norm).1,
    fun a => (hSmear X' a (hProjected a)).1, ?_⟩
  apply Finset.sum_congr rfl
  intro a _
  rw [(hSmear X a (hFull a).of_norm).2, (hSmear X' a (hProjected a)).2]
  exact sub_eq_zero.mp (((hFull a).of_norm.tsum_sub (hProjected a)).symm.trans (hDiff a).tsum_eq)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
