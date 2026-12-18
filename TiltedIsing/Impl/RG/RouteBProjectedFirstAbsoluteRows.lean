-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedFirstFullRows
public import TiltedIsing.Impl.RG.RouteBPhysicalContactTranslation
import all TiltedIsing.Impl.RG.DensityPhysicalUnitMemory

/-! # Absolute zero-jet singleton rows at shell one -/

public section

open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open Packet3

/-- The full local table has absolutely summable tested anchor rows. This
includes the diagonal entries retained by both expansions. -/
theorem packet8RouteBProjected_firstLocalAnchor_norm_summable
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (t : Fin 3)
    {R : ℝ} (A : Pt → ℂ) (hA : Summable fun z => ‖A z‖)
    (φ : JetLowFamily R 2) (a b : Fin 4) :
    Summable (fun z : Pt =>
      ‖A z * sourceLocal (z, t) ((packet8NativeRunYPhysical T).source 1 (z, t))
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) (fun _ => anchor (z, t)) *
        ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (anchor (z, t))‖) := by
  let l : Fin 2 → JetLeg := fun i => (![a, b] i, JetMultiIndex.zero)
  let c (z : Pt) := sourceLocal (z, t) ((packet8NativeRunYPhysical T).source 1 (z, t))
    2 l (fun _ => anchor (z, t))
  have hContact (z : Pt) (v u : Fin 2) :
      ‖(packet8NativeRunYPhysical T).source 1 (z, t) v u‖ =
        ‖(packet8NativeRunYPhysical T).source 1 (0, t) v u‖ := by
    change ‖(packet8NativeRunY T).source (0+1) (z, t) v u‖ = _
    change _ = ‖(packet8NativeRunY T).source (0+1) (0, t) v u‖
    rw [packet8NativeRunY_source_succ, packet8NativeRunY_source_succ,
      packet8NativeRunYContact_eq_origin_mul_character, norm_mul,
      renormalizedLatticeCharacter_norm, mul_one]
  have hc (z : Pt) : ‖c z‖ = ‖c 0‖ := by
    dsimp only [c]
    rw [routeB_sourceLocal_onSite _ _ l (fun _ => rfl),
      routeB_sourceLocal_onSite _ _ l (fun _ => rfl)]
    split_ifs <;> simp only [norm_neg, hContact]
  let M := ∏ i, ∫ k, ‖((φ i (l i).1).jet (l i).2).density k‖
    ∂((φ i (l i).1).jet (l i).2).spectralMeasure
  have hTest (z : Pt) : ‖∏ i, φ.jetValue i (l i) (anchor (z,t))‖ ≤ M := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => ((φ i (l i).1).jet (l i).2).norm_value_le _)
  refine ((hA.mul_right ‖c 0‖).mul_right M).of_nonneg_of_le
    (fun _ => norm_nonneg _) ?_
  intro z
  change ‖A z * c z * ∏ i, φ.jetValue i (l i) (anchor (z,t))‖ ≤ _
  simp only [norm_mul, hc]
  exact mul_le_mul_of_nonneg_left (hTest z) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The full shell-one zero-jet tested row has absolute joint mass. The
inherited trim vanishes on this derivative word, leaving the on-site
source table. -/
theorem packet8RouteBProjected_firstFullRows_zeroJet
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (t : Fin 3)
    (R : ℝ) (A : Pt → ℂ) (hA : Summable fun z => ‖A z‖)
    (φ : JetLowFamily R 2) :
    Summable (fun p : Pt × (Fin 2 → Pt) => ‖∑ a : Fin 4, ∑ b : Fin 4,
      (packet8NativeRunYPhysical T).toPrimitive.sourcePrepared 1 [(p.1, t)]
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
        (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))‖) := by
  apply packet8RouteBProjected_firstFullRows_of_trimmedPrefix_and_localAnchor T t R A φ
  · intro a b
    have hz (p : Pt × (Fin 2 → Pt)) :
        (packet8NativeRunYPhysical T).toPrimitive.sourcePrefix 1 ((p.1, t), [])
          2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 = 0 := by
      simp only [Item5PrimitivePrefix.sourcePrefix, ite_true]
      exact sourceR_zeroDerivative _ _ _ _ _ _
    simp only [sourceRGRawNormalize, hz, mul_zero, zero_mul, norm_zero, summable_zero]
  · exact packet8RouteBProjected_firstLocalAnchor_norm_summable T t A hA φ

/-- The first physical and projected singleton zero-jet rows have equal
joint tested sums on the small source band. -/
theorem packet8RouteBProjected_firstPrepared_joint_eq_zeroJet
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (t : Fin 3)
    (r R : ℝ) (A : Pt → ℂ) (hA : RouteBBandProfile r A)
    (hr : r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8)
    (φ : JetLowFamily R 2)
    (hs : ∀ i a, ∀ᵐ q ∂(φ i a).spectralMeasure,
      momentumNorm ((movingNativeChart T.native).A (q.re, q.im)) ≤
        2 * infraredScale (movingNativeChart T.native).shell 0) :
    let Y := packet8NativeRunYPhysical T
    let row (X : Item5PrimitivePrefix (physicalKernelChart (movingNativeChart T.outer) false))
        (p : Pt × (Fin 2 → Pt)) :=
      ∑ a : Fin 4, ∑ b : Fin 4,
        X.sourcePrepared 1 [(p.1, t)] 2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
          (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))
    Summable (row Y.toPrimitive) ∧ Summable (row Y.withoutLocalMass.toPrimitive) ∧
      (∑' p, row Y.toPrimitive p) = ∑' p, row Y.withoutLocalMass.toPrimitive p := by
  intro Y row
  have hFull : Summable (row Y.toPrimitive) :=
    (packet8RouteBProjected_firstFullRows_zeroJet T t R A hA.1 φ).of_norm
  have hDiff : Summable (fun p => row Y.toPrimitive p - row Y.withoutLocalMass.toPrimitive p) := by
    simpa only [row, sourceRGRawSub, sub_mul, Finset.sum_sub_distrib] using
      (packet8RouteBProjected_firstPrepared_joint_hasSum_zero T t r R A hA hr φ hs).summable
  have hProjected : Summable (row Y.withoutLocalMass.toPrimitive) := by
    simpa only [sub_sub_cancel] using hFull.sub hDiff
  exact ⟨hFull, hProjected,
    packet8RouteBProjected_firstPrepared_joint_eq_of_summable T t r R A hA hr φ hs hFull⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
