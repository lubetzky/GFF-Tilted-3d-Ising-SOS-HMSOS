-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeBranch

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickSlopeSlices
import Mathlib.Tactic

/-! # The actual moved slope slice on an inherited ordinary branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- An untouched moved sibling has one centered relative position
configuration in this complete label. Its radius is paid by the line
or the surviving minor slot. The tag only tests the current local
endpoint. -/
theorem ordinaryPinnedBranchInput_slope_summable_of_oriented
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (hi : i ≠ k) (hc : c i ≠ .regular)
    (α : Fin (q + q + n) → JetLeg) (w axis : Fin 2) (v : ℂ)
    (L : WickSineLeaf a i) (hL : item5OrientedSlope a i α w axis = some L) :
    let P := if i < k then Y else X
    let H : Hist j := fun u => P.history u.val
    let U := (Item5CenteredState.localState D).component H (P.source j) [] (c i)
    let l := α ∘ (a.words i).get
    let A (y : {y : Fin (a.words i).length → JetLeg × Pt // (y L.fixed).2 = 0}) :=
      (if (Prod.fst ∘ y.val) = l then
        X.ordinaryPinnedBranchInput Y j F κ τ keep a mask c k i α y.val else 0).toReal
    U.slope = some ((w, axis), v) →
      Summable A ∧ (∑' y, A y) ≤
        (if keep [some j] then wickSineSlopeLabelSlice w v l else 0) := by
  intro P H U l A hU
  obtain ⟨hflavor, _, _, hword⟩ := item5OrientedSlope_spec hL
  let L' : WickSineLeaf a i := { L with coefficient := v }
  let s := infraredScale D.shell j
  let K : Fin (r + 1) → JetKernel D.p := fun _ => JetKernel.zero D.p
  let B (y : {y : Fin (a.words i).length → JetLeg × Pt // (y L.fixed).2 = 0}) :=
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) *
      ‖wickSineCenteredInput s mask K (some L') L.fixed y‖
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have horder : jetWordOrder l = 0 := by
    have hzero (p : Fin (a.words i).length) : (l p).2 = JetMultiIndex.zero := by
      have hh := congrArg Prod.snd
        (congrFun hword (L.order.symm (Fin.cast L.length_eq p)))
      have hcoord (k : Fin 2) : (jetQuadraticWord w JetMultiIndex.zero k).2 = JetMultiIndex.zero := by
        fin_cases k <;> rfl
      simpa only [l, Function.comp_apply, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self, hcoord] using hh
    simp [jetWordOrder, hzero, JetMultiIndex.order, JetMultiIndex.zero]
  have htag : Item5AddressFamily.allSegmentsWeight D τ keep [some j] [] [] =
      (if keep [some j] then 1 else 0) := by
    by_cases ht : keep [some j] <;>
      simp [Item5AddressFamily.allSegmentsWeight, ht]
  have hpt (y : {y : Fin (a.words i).length → JetLeg × Pt // (y L.fixed).2 = 0}) :
      A y ≤ if keep [some j] then B y else 0 := by
    by_cases hy : Prod.fst ∘ y.val = l
    · let z := item5CentresForChild a i α y.val
      have hx : (fun t => (z ((a.words i).get t)).2) = Prod.snd ∘ y.val :=
        funext (item5CentresForChild_word a i α y.val)
      have he : Prod.fst ∘ z = α := rfl
      have hx0 : (z ((a.words i).get L.fixed)).2 = 0 := (congrFun hx _).trans y.property
      have hv := item5CenteredChild_slope_eq_centeredInput mask i z w axis v L
        (show item5OrientedSlope a i (Prod.fst ∘ z) w axis = some L by rw [he]; exact hL)
        U.regular D s
      have ht : (⟨fun k => ((z ((a.words i).get k)).1,
          (z ((a.words i).get k)).2 - (z ((a.words i).get L.fixed)).2), sub_self _⟩ :
          {y : Fin (a.words i).length → JetLeg × Pt // (y L.fixed).2 = 0}) = y := by
        apply Subtype.ext
        funext t
        refine Prod.ext (congrFun hy t).symm ?_
        change (z ((a.words i).get t)).2 - (z ((a.words i).get L.fixed)).2 = (y.val t).2
        rw [hx0, sub_zero]
        exact congrFun hx t
      dsimp only at hv
      rw [ht] at hv
      have hu : U = ⟨U.regular, some ((w, axis), v)⟩ := by rw [← hU]
      have hz := calc
        (item5CenteredChild a mask U i z).2 =
            (item5CenteredChild a mask ⟨U.regular, some ((w, axis), v)⟩ i z).2 :=
          congrArg (fun u => (item5CenteredChild a mask u i z).2) hu
        _ = wickSineCenteredInput s mask K (some L') L.fixed y := hv
      unfold A ordinaryPinnedBranchInput ordinaryInheritedChildMass
      simp only [hy, hi, hc, false_and, ite_false, ite_true, zero_mul, add_zero, htag]
      change (ENNReal.ofReal (s ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
        (‖(item5CenteredChild a mask U i z).2‖ₑ * (if keep [some j] then 1 else 0))).toReal ≤ _
      rw [horder, pow_zero, one_mul, hz]
      by_cases ht : keep [some j]
      · simp only [ht, ite_true, mul_one, ENNReal.toReal_mul, toReal_enorm, B]
        rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
        exact le_rfl
      · simp [ht]
    · by_cases ht : keep [some j] <;>
        simp [A, hy, ht, B, mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)]
  obtain ⟨hB, hmass⟩ := wickSineCenteredInput_slice_bound_of_some a s κ hs mask K i L'
    L.fixed l (by simpa only [L', l, Function.comp_apply, hflavor] using hword)
  have hnonneg (y : {y : Fin (a.words i).length → JetLeg × Pt // (y L.fixed).2 = 0}) :
      0 ≤ A y := ENNReal.toReal_nonneg
  by_cases ht : keep [some j]
  · have hle : ∀ y, A y ≤ B y := by simpa only [ht, ite_true] using hpt
    have hA := hB.of_nonneg_of_le hnonneg hle
    change (∑' y, B y) ≤ wickSineSlopeLabelSlice L'.flavor L'.coefficient l at hmass
    rw [show L'.flavor = w from hflavor, show L'.coefficient = v from rfl] at hmass
    exact ⟨hA, (hA.tsum_le_tsum hle hB).trans (by simpa only [ht, ite_true] using hmass)⟩
  · have hzero (y : {y : Fin (a.words i).length → JetLeg × Pt // (y L.fixed).2 = 0}) : A y = 0 :=
      le_antisymm (by simpa only [ht, ite_false] using hpt y) (hnonneg y)
    rw [funext hzero, ite_eq_right ht]
    simp

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
