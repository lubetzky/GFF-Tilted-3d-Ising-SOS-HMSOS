-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedFirstBilinearTest
import TiltedIsing.Impl.RG.SelectedPairSourceTranslation
import TiltedIsing.Impl.RG.JetKernelOrderedAbsoluteSums

/-! # First singleton tests outside the bilinear sector -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The shell-zero ordered field inherits the correction endpoint's spatial
translation on the matched run. -/
theorem packet8RouteBProjected_zeroOrderedField_covariant
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) :
    let Y := packet8NativeRunYPhysical T
    PhysicalT2SourceCovariant T.outer.shell.p
      (orderedField (Y.toPrimitive.paired 0) (Y.toPrimitive.sourcePrepared 0)) := by
  intro Y
  have h : PhysicalT2SourceCovariant T.outer.shell.p (Y.toPrimitive.sourcePrepared 0) := by
    intro z word n a x
    cases word with
    | nil =>
      simp only [List.map_nil, Y, packet8NativeRunYPhysical_prepared_zero T hT]
      exact T.compensated.translate n a x z
    | cons e es =>
      simp only [List.map_cons, Y, packet8NativeRunYPhysical_prepared_zero T hT]
      exact packet8NativeCorrectedSource_translate_intrinsic T (e :: es) n a x z
  exact h.orderedField _

/-- Away from field degree two, the first preparations have identical
smeared tests. Their shared normalized carry has absolute rows from its
origin disc mass. -/
theorem packet8RouteBProjected_firstNonbilinearTest_of_discMass
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    (t : Fin 3) {κ ρ s R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (A : Pt → ℂ) (hA : Summable fun z => ‖A z‖)
    (S : Set ℂ) (n : ℕ) (hn : n ≠ 2) :
    let Y := packet8NativeRunYPhysical T
    let X := Y.toPrimitive
    let ζ := 1 + KernelChart.z (X.state 1).1
    let U := orderedField (X.paired 0) (X.sourcePrepared 0)
    let V := fun word => sourceRGRawNormalize ζ (U word)
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖V [(0,t)] z.1 z.2.1 z.2.2‖) →
    RouteBTestedEq R S n (routeBSmear₁ A t (X.sourcePrepared 1))
      (routeBSmear₁ A t (Y.withoutLocalMass.toPrimitive.sourcePrepared 1)) := by
  intro Y X ζ U V hDisc φ _
  have hCov : PhysicalT2SourceCovariant T.outer.shell.p V := by
    intro z word k a x
    have h := packet8RouteBProjected_zeroOrderedField_covariant T hT z word k a x
    simp only [V, sourceRGRawNormalize]
    rw [show U (word.map (physicalT2ShiftEdge z)) k a (fun i => x i + z) = _ from h, mul_assoc]
  have hFull (z : Pt) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      X.sourcePrepared 1 [(z,t)] n a x = V [(z,t)] n a x := by
    change sourceRGRawAdd
        (sourceRGRawNormalize ζ ((physicalKernelChart (movingNativeChart T.outer) false).sourceR
          1 (z,t) (U [(z,t)]))) (sourceLocal (z,t) (Y.source 1 (z,t))) n a x = _
    simp only [KernelChart.sourceR, sourceRGRawNormalize, sourceRGRawAdd, sourceRGRawSub,
      sourceLocal, liftBilinear, sourceRGRawSector, dite_eq_right hn, sub_self, add_zero, V]
  have hProjected (z : Pt) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      Y.withoutLocalMass.toPrimitive.sourcePrepared 1 [(z,t)] n a x =
        X.sourcePrepared 1 [(z,t)] n a x := by
    have h := congrFun (congrFun (congrFun
      (Y.sourcePrepared_one_sub_withoutLocalMass_singleton (z,t)) n) a) x
    simp only [sourceRGRawSub, sourceLocal, liftBilinear, sourceRGRawSector, dite_eq_right hn,
      sub_self] at h
    exact (sub_eq_zero.mp h).symm
  have hS (a : Fin n → JetLeg) :
      Summable (fun x => routeBSmear₁ A t (X.sourcePrepared 1) n a x *
        ∏ i, φ.jetValue i (a i) (x i)) := by
    let f (x : Fin n → Pt) : HmsosSampledSourceCoefficient := ⟨n, a, x⟩
    have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd (Sigma.mk.inj h).2.eq
    let c := ((ρ * Real.sqrt s) ^ n / (n.factorial : ℝ)) * s ^ jetWordOrder a * (s ^ 2)⁻¹
    have hc : 0 < c := by dsimp [c]; positivity
    have hOrigin : Summable (fun x => ‖V [(0,t)] n a x‖) := by
      apply (summable_mul_left_iff hc.ne').mp
      refine (hDisc.comp_injective hf).of_nonneg_of_le (fun x => by positivity) ?_
      intro x
      change c * ‖V [(0,t)] n a x‖ ≤
        hmsosSampledSourceDiscWeight κ ρ s 0 (f x) * ‖V [(0,t)] n a x‖
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simp only [hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight, f, c, mul_assoc]
      have hw : 1 ≤ jetPositionWeight κ s (Fin.cons 0 x) :=
        Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
      gcongr
      exact le_mul_of_one_le_right (by positivity) hw
    have hJoint := packet8RouteB_joint_translated_majorant (fun z : Pt => fun _ => anchor (z,t))
      (fun z => ‖A z‖) (fun x => ‖V [(0,t)] n a x‖) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) hA hOrigin
    have hAbs : Summable (fun q : Pt × (Fin n → Pt) => ‖A q.1 * V [(q.1,t)] n a q.2‖) := by
      refine hJoint.congr ?_
      intro q
      have he : physicalT2ShiftEdge (anchor (q.1,t)) (0,t) = (q.1,t) := by
        rw [routeB_source_anchor_coord]
        simp [physicalT2ShiftEdge, selectedPatchFourierCoord]
      have h := hCov.norm_translate (anchor (q.1,t)) [(0,t)] n a
        (fun i => q.2 i - anchor (q.1,t))
      change ‖A q.1‖ * ‖V [(0,t)] n a (fun i => q.2 i - anchor (q.1,t))‖ =
        ‖A q.1 * V [(q.1,t)] n a q.2‖
      simpa only [norm_mul, List.map_cons, List.map_nil, he, sub_add_cancel] using
        congrArg (fun b : ℝ => ‖A q.1‖ * b) h.symm
    have hSmear := jetOrdered_norm_tsum_summable (fun z x => A z * V [(z,t)] n a x) hAbs
    let M := ∏ i, ∫ k, ‖((φ i (a i).1).jet (a i).2).density k‖
      ∂((φ i (a i).1).jet (a i).2).spectralMeasure
    have hTest (x : Fin n → Pt) : ‖∏ i, φ.jetValue i (a i) (x i)‖ ≤ M := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => ((φ i (a i).1).jet (a i).2).norm_value_le _)
    apply summable_norm_iff.mp
    refine (hSmear.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro x
    rw [norm_mul]
    simp only [routeBSmear₁, hFull]
    exact mul_le_mul_of_nonneg_left (hTest x) (norm_nonneg _)
  have he (a : Fin n → JetLeg) (x : Fin n → Pt) :
      routeBSmear₁ A t (Y.withoutLocalMass.toPrimitive.sourcePrepared 1) n a x =
        routeBSmear₁ A t (X.sourcePrepared 1) n a x := by
    simp only [routeBSmear₁, hProjected]
  simp only [he]
  exact ⟨hS, hS, trivial⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

namespace TiltedIsing.Impl.RG.Packet3

/-- A shell-one pair inherits exactly the same field kernel on both runs.
The new local contact is a singleton insertion. -/
theorem Item5PrescribedExpansion.withoutLocalMass_sourcePrepared_one_pair
    {D : KernelChart} (Y : Item5PrescribedExpansion D) (e f : CoefficientRgEdge) :
    Y.withoutLocalMass.toPrimitive.sourcePrepared 1 [e,f] =
      Y.toPrimitive.sourcePrepared 1 [e,f] := by
  rw [Y.withoutLocalMass_sourcePrepared_one]
  rfl

end TiltedIsing.Impl.RG.Packet3
