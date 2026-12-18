-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPairSmearing
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceRowEnvelope

/-! # The absolute shell-one pair test from the predecessor envelope -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 MeasureTheory
open scoped ENNReal

/-- At the origin pin the prepared predecessor envelope controls the
absolute mass over the second anchor and all field positions. -/
theorem packet8RouteB_pair_origin_mass_of_preparedEnvelope
    (U : SourceWord → Raw) (c : Fin 2 → Fin 3) {κ b s : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s) {L : ENNReal} (hL : L < ⊤)
    (hEnv : Env (fun u (r : Item5RelativeSourceSlot 1) =>
      let v := r.atAnchor u
      r.weight κ b s s u * ‖U v.word v.degree v.legs v.positions‖ₑ) L)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    Summable (fun q : Pt × (Fin (n + 2) → Pt) =>
      ‖U [(0,c 0),(q.1,c 1)] (n + 2) a q.2‖) := by
  let e (v : Pt) : Item5PinnedSources 1 0 := ⟨![(0,c 0),(v,c 1)], rfl⟩
  let f (q : Pt × (Fin (n + 2) → Pt)) : Item5RelativeSourceSlot 1 := ⟨n, (q.2, e q.1), a⟩
  have hf : Function.Injective f := by
    intro q r h
    have hargs := (Sigma.mk.inj h).2.eq
    have hz := congrArg (fun v => (v.1.2.val 1).1) hargs
    have hx := congrArg (fun v => v.1.1) hargs
    exact Prod.ext hz hx
  let C : ℝ := b ^ (n + 2) / (n + 2).factorial *
    s ^ (-engineeringDimension (n + 2) 2) * s ^ jetWordOrder a
  have hC : 0 < C := by dsimp [C]; positivity
  let row (r : Item5RelativeSourceSlot 1) : ENNReal :=
    r.weight κ b s s 0 *
      ‖U (r.atAnchor 0).word (r.atAnchor 0).degree (r.atAnchor 0).legs (r.atAnchor 0).positions‖ₑ
  have hSum : Summable (fun r => (row r).toReal) :=
    ENNReal.summable_toReal ((hEnv.tsum_le 0).trans_lt hL).ne
  apply (summable_mul_left_iff hC.ne').mp
  refine (hSum.comp_injective hf).of_nonneg_of_le
    (fun q => mul_nonneg hC.le (norm_nonneg (U _ _ _ _))) ?_
  intro q
  have hShift : item5TranslateSourcePlacement (n + 2) 1 0 0 (q.2, e q.1) =
      (q.2, e q.1) := by
    apply Prod.ext
    · funext j
      change q.2 j + (0 - 0) = q.2 j
      simp
    · apply Subtype.ext
      funext j
      change item5SourceAt (anchor ((e q.1).val j) + (0 - 0)) ((e q.1).val j).2 = _
      rw [sub_self, add_zero, item5SourceAt_reconstruct]
  have hw : 1 ≤ Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append q.2 (anchor ∘ (e q.1).val)))) :=
    Real.one_le_exp (mul_nonneg hκ ((Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)))
  have hWord : List.ofFn (e q.1).val = [(0,c 0),(q.1,c 1)] := by
    simp [e, List.ofFn_succ]
  have hw₀ : 0 ≤ C * Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append q.2 (anchor ∘ (e q.1).val)))) :=
    mul_nonneg hC.le (Real.exp_pos _).le
  simp only [Function.comp_apply, row, Item5RelativeSourceSlot.weight,
    Item5RelativeSourceSlot.atAnchor, f, hShift, hWord, ENNReal.toReal_mul, toReal_enorm]
  change C * _ ≤ (ENNReal.ofReal (C * Real.exp (κ * wickSpatialLength
    (wickSpatialSites s (Fin.append q.2 (anchor ∘ (e q.1).val)))))).toReal * _
  rw [ENNReal.toReal_ofReal hw₀]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hw) (norm_nonneg _)

/-- Shell one has the same normalized pair carry in the two runs. The
absolute two-source predecessor envelope supplies both tested sums. -/
theorem packet8RouteBProjected_firstPairTest_of_preparedEnvelope
    {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {κ b s : ℝ} (hκ : 0 ≤ κ) (hb' : 0 < b) (hs : 0 < s) {L : ENNReal} (hL : L < ⊤)
    (c : Fin 2 → Fin 3) (A B : Pt → ℂ) (hA : Summable fun u => ‖A u‖)
    (hB : Summable fun u => ‖B u‖) (R : ℝ) (S : Set ℂ) (n : ℕ) :
    let Y := packet8NativeRunYPhysical T
    let U := Y.toPrimitive.sourcePrepared 1
    Env (fun u (r : Item5RelativeSourceSlot 1) =>
      let v := r.atAnchor u
      r.weight κ b s s u * ‖U v.word v.degree v.legs v.positions‖ₑ) L →
    RouteBTestedEq R S (n + 2) (routeBSmear₂ A B c U)
      (routeBSmear₂ A B c (Y.withoutLocalMass.toPrimitive.sourcePrepared 1)) := by
  intro Y U hEnv
  let X := Y.toPrimitive
  let ζ := 1 + KernelChart.z (X.state 1).1
  let V := fun word => sourceRGRawNormalize ζ (orderedField (X.paired 0) (X.sourcePrepared 0) word)
  have hPair (u v : Pt) : U [(u,c 0),(v,c 1)] = V [(u,c 0),(v,c 1)] := by
    funext k a x
    simp only [U, X, V, ζ, Item5PrimitivePrefix.sourcePrepared,
      KernelChart.sourceInput, Item5PrimitivePrefix.sourcePrefix, List.cons_ne_nil,
      and_false, ite_false, sourceRGRawAdd, add_zero]
  have hCov : PhysicalT2SourceCovariant T.outer.shell.p V := by
    intro t word k a x
    have h := packet8RouteBProjected_zeroOrderedField_covariant T hT t word k a x
    simp only [V, sourceRGRawNormalize]
    rw [show orderedField (X.paired 0) (X.sourcePrepared 0) (word.map (physicalT2ShiftEdge t))
      k a (fun j => x j + t) = _ from h, mul_assoc]
  have hEq : routeBSmear₂ A B c (Y.withoutLocalMass.toPrimitive.sourcePrepared 1) =
      routeBSmear₂ A B c U := by
    funext k a x
    simp only [routeBSmear₂, U, Y.withoutLocalMass_sourcePrepared_one_pair]
  rw [hEq]
  intro φ _
  have hTested (a : Fin (n + 2) → JetLeg) :
      Summable (fun x => routeBSmear₂ A B c U (n + 2) a x *
        ∏ j, φ.jetValue j (a j) (x j)) := by
    have hMass := packet8RouteB_pair_origin_mass_of_preparedEnvelope U c hκ hb' hs hL hEnv n a
    have hOrigin : Summable (fun q : Pt × (Fin (n + 2) → Pt) =>
        ‖V [(0,c 0),(q.1,c 1)] (n + 2) a q.2‖) := by
      simpa only [← hPair] using hMass
    have hSmear := (packet8RouteB_pair_smear_mass hCov A B hA
      (tsum_nonneg fun _ => norm_nonneg _) (fun v => hB.le_tsum v (fun _ _ => norm_nonneg _))
      c a hOrigin).2
    have hS : Summable (fun x => ‖routeBSmear₂ A B c U (n + 2) a x‖) := by
      simpa only [routeBSmear₂, ← hPair] using hSmear
    let M := ∏ j, ∫ k, ‖((φ j (a j).1).jet (a j).2).density k‖
      ∂((φ j (a j).1).jet (a j).2).spectralMeasure
    have hTest (x : Fin (n + 2) → Pt) : ‖∏ j, φ.jetValue j (a j) (x j)‖ ≤ M := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j _ => ((φ j (a j).1).jet (a j).2).norm_value_le _)
    apply Summable.of_norm
    refine (hS.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hTest x) (norm_nonneg _)
  exact ⟨hTested, hTested, rfl⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
