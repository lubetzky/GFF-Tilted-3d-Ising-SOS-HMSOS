-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBLocalMassProjection
public import TiltedIsing.Impl.RG.RouteBPhysicalContactTranslation
public import TiltedIsing.Impl.RG.RouteBProjectedMassMomentum
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeDegreeCaps
import TiltedIsing.Impl.RG.JetKernelOneStepWickRunningIntegration

/-! # The signed source-input change at positive shells -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Source projection leaves the paired covariance and the empty incoming
word unchanged at every depth. -/
theorem Item5PrescribedExpansion.withoutLocalMass_ordinaryInputs
    {D : KernelChart} (Y : Item5PrescribedExpansion D) (j : ℕ) :
    Y.withoutLocalMass.toPrimitive.paired j = Y.toPrimitive.paired j ∧
      Y.withoutLocalMass.toPrimitive.sourcePrepared j [] = Y.toPrimitive.sourcePrepared j [] := by
  refine ⟨rfl, ?_⟩
  have hHistory : Y.withoutLocalMass.toPrimitive.history = Y.toPrimitive.history := rfl
  have hPair (k : ℕ) : Y.withoutLocalMass.toPrimitive.paired k = Y.toPrimitive.paired k := rfl
  have hOrd (k : ℕ) : Y.withoutLocalMass.toPrimitive.ordinaryPrefix k =
      Y.toPrimitive.ordinaryPrefix k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Item5PrimitivePrefix.ordinaryPrefix, hHistory, hPair, ih]
  simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
    Item5PrimitivePrefix.state, hHistory, hOrd]

/-- For each positive shell and nonempty source word, the signed change
of the prepared input is the normalized inherited change plus one
removed local mixed bilinear for a singleton word. -/
theorem Item5PrescribedExpansion.sourcePrepared_sub_withoutLocalMass_cons
    {D : KernelChart} (Y : Item5PrescribedExpansion D) {j : ℕ} (hj : j ≠ 0)
    (e : CoefficientRgEdge) (es : SourceWord) :
    let P := Y.toPrimitive
    let Q := Y.withoutLocalMass.toPrimitive
    sourceRGRawSub (P.sourcePrepared j (e :: es)) (Q.sourcePrepared j (e :: es)) =
      sourceRGRawAdd (sourceRGRawNormalize (1 + KernelChart.z (P.state j).1)
        (sourceRGRawSub (P.sourcePrefix j (e, es)) (Q.sourcePrefix j (e, es))))
        (if es = [] then sourceLocal e (fun v u => if v = u then 0 else Y.source j e v u)
          else fun _ _ _ => 0) := by
  intro P Q
  have hState : (Q.state j).1 = (P.state j).1 := rfl
  have hP (v u : Fin 2) : P.source j e v u = Y.source j e v u := rfl
  have hQ (v u : Fin 2) : Q.source j e v u = if v = u then Y.source j e v u else 0 := rfl
  funext n a x
  simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
    sourceRGRawAdd, sourceRGRawSub, hState, sourceRGRawNormalize]
  by_cases h : es = []
  · simp only [h, and_true, ite_true]
    rw [ite_eq_left hj, ite_eq_left hj]
    have hLocal := item5_sourceLocal_sub e (Q.source j e) (P.source j e) n a x
    have hTable : (fun v u => P.source j e v u - Q.source j e v u) =
        (fun v u => if v = u then 0 else Y.source j e v u) := by
      funext v u
      rw [hP, hQ]
      by_cases hvu : v = u <;> simp [hvu]
    rw [hTable] at hLocal
    rw [hLocal]
    ring
  · simp only [h, and_false, ite_false]
    ring

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The new local term in the signed recursion carries the mixed Fermi
phase on every positive shell, independently of the inherited change. -/
theorem packet8RouteBProjected_removedLocal_translate
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (z : ℤ × ℤ) (r : Fin 3)
    {v u : Fin 2} (hvu : v ≠ u) :
    let Y := packet8NativeRunYPhysical T
    let a : Fin 2 → JetLeg := ![(jetBlackLabel v, JetMultiIndex.zero),
      (jetWhiteLabel u, JetMultiIndex.zero)]
    let c (e : CoefficientRgEdge) := if v = u then 0 else Y.source (j + 1) e v u
    c (z, r) = c (0, r) *
      renormalizedLatticeCharacter (jetWordMomentum T.native.shell.p a)
        (selectedPatchFourierCoord z) := by
  intro Y a c
  dsimp only [c]
  simp only [hvu, ite_false]
  change (packet8NativeRunY T).source (j + 1) (z, r) v u =
    (packet8NativeRunY T).source (j + 1) (0, r) v u *
      renormalizedLatticeCharacter (jetWordMomentum T.native.shell.p a)
        (selectedPatchFourierCoord z)
  rw [packet8NativeRunY_source_succ T j, packet8NativeRunY_source_succ T j]
  exact packet8NativeRunYContact_eq_origin_mul_character T (j + 1) z r v u

/-- The two native shell multipliers of a removed local mixed bilinear
have disjoint support on the conserving transfer surface. Each incident
leg may belong to the receiving shell or any later shell. -/
theorem packet8RouteBProjected_mixedShellMultipliers_mul_eq_zero
    (A : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j k l : ℕ) (hk : j ≤ k) (hl : j ≤ l)
    {v u : Fin 2} (hvu : v ≠ u) (qB qW p : ℝ × ℝ)
    (hp : ‖p‖ ≤ momentumTorusDistance (A.shell.p 0) (A.shell.p 1) / 8)
    (hRec : InfraredReciprocalMomentum ((A.shell.p v - A.shell.p u) + (qB - qW) + p)) :
    let D := physicalNativeShellChart (movingNativeChart A)
    criticalComplexShells D z false k v qB * criticalComplexShells D z false l u qW = 0 := by
  intro D
  by_contra h
  have supportAt (m : ℕ) (hm : j ≤ m) (w : Fin 2) (q : ℝ × ℝ)
      (hq : criticalComplexShells D z false m w q ≠ 0) :
      momentumNorm ((movingNativeChart A).A q) ≤ 2 * infraredScale (movingNativeChart A).shell j := by
    have hs := jetWickAdaptedRunningMultiplier_support D m w
      (fun p => 1 + z m * (adaptedInfraredCutoff D m p : ℂ))
      (criticalComplexCumulativeNormalization z (m - 1)) (1 + z m) false hq
    exact hs.2.trans (mul_le_mul_of_nonneg_left (Packet8NativeTrajectoryAt.infraredScale_le_of_le D.shell hm) (by norm_num))
  have hB := supportAt k hk v qB (fun hz => h (by rw [hz, zero_mul]))
  have hW := supportAt l hl u qW (fun hz => h (by rw [hz, mul_zero]))
  exact routeB_mixedLocalMomentum_ne_reciprocal_on_halfChart A j hvu qB qW p hB hW hp hRec

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
