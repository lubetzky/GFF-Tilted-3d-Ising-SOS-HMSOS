-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeBranch

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialSampler
import TiltedIsing.Impl.RG.JetKernelLocalReadout
import Mathlib.Tactic

/-! # On-site mass and quartic slices on an inherited ordinary branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The local mass and quartic components have exactly one pinned
relative tuple at fixed ordered labels. Its amplitude carries the
actual prepared field units and its tag is the current shell. -/
theorem ordinaryPinnedBranchInput_onsite_hasSum
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1)) (hi : i ≠ k)
    (hc : c i = .quartic ∨ ∃ w, c i = .mass w)
    (p : Fin (a.words i).length) (α : Fin (q + q + n) → JetLeg) :
    let P := if i < k then Y else X
    let H : Hist j := fun u => P.history u.val
    let U := (Item5CenteredState.localState D).component H (P.source j) [] (c i)
    let s := infraredScale D.shell j
    let l := α ∘ (a.words i).get
    let A (y : {y : Fin (a.words i).length → JetLeg × Pt // (y p).2 = 0}) :=
      (if Prod.fst ∘ y.val = l then
        X.ordinaryPinnedBranchInput Y j F κ τ keep a mask c k i α y.val else 0).toReal
    HasSum A (if mask i l ∧ keep [some j] then
      s ^ jetWordOrder l * ‖U.regular (a.words i).length l 0‖ else 0) := by
  intro P H U s l A
  have hregular : c i ≠ .regular := by
    rcases hc with h | ⟨w, h⟩ <;> rw [h] <;> simp
  have hnone : U.slope = none := by
    rcases hc with h | ⟨w, h⟩ <;> simp only [U, h, Item5CenteredState.component]
  have honsite {d : ℕ} (a : Fin d → JetLeg) (x : Fin d → Pt) (hx : ¬ ∀ i j, x i = x j) :
      U.regular d a x = 0 := by
    rcases hc with h | ⟨w, h⟩
    · simp only [U, h, Item5CenteredState.component]
      exact jetLocalQuartic_isOnsite D.p (H (Fin.last j)).1.2.2 _ _ _ hx
    · simp only [U, h, Item5CenteredState.component, JetKernel.normalize]
      rw [jetLocalQuadratic_isOnsite D.p w JetMultiIndex.zero
        ((s : ℂ) * (H (Fin.last j)).1.1 w) _ _ _ hx, mul_zero]
  have hdegree (l' : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → Pt)
      (h : 4 < (a.words i).length) : U.regular (a.words i).length l' x = 0 := by
    rcases hc with hq | ⟨w, hw⟩
    · simp [U, hq, Item5CenteredState.component, jetLocalQuartic, JetKernel.onsite,
        show (a.words i).length ≠ 4 by omega]
    · simp [U, hw, Item5CenteredState.component, JetKernel.normalize, jetLocalQuadratic,
        JetKernel.onsite, show (a.words i).length ≠ 2 by omega]
  have htag : Item5AddressFamily.allSegmentsWeight D τ keep [some j] [] [] =
      (if keep [some j] then 1 else 0) := by
    by_cases ht : keep [some j] <;> simp [Item5AddressFamily.allSegmentsWeight, ht]
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  let y₀ : {y : Fin (a.words i).length → JetLeg × Pt // (y p).2 = 0} :=
    ⟨fun u => (l u, 0), rfl⟩
  let C := if mask i l ∧ keep [some j] then
    s ^ jetWordOrder l * ‖U.regular (a.words i).length l 0‖ else 0
  have hA (y : {y : Fin (a.words i).length → JetLeg × Pt // (y p).2 = 0}) :
      A y = if Prod.fst ∘ y.val = l ∧ mask i l ∧ keep [some j] then
        s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val))) *
          ‖U.regular (a.words i).length l (Prod.snd ∘ y.val)‖ else 0 := by
    let z := item5CentresForChild a i α y.val
    have hl : (fun v => (z ((a.words i).get v)).1) = l := rfl
    have hx : (fun v => (z ((a.words i).get v)).2) = Prod.snd ∘ y.val :=
      funext (item5CentresForChild_word a i α y.val)
    have hloc : (item5CenteredChild a mask U i z).2 =
        if mask i l then U.regular (a.words i).length l (Prod.snd ∘ y.val) else 0 := by
      unfold item5CenteredChild
      simp only [hnone, hl, hx]
    unfold A ordinaryPinnedBranchInput ordinaryInheritedChildMass
    simp only [hi, ite_false, hregular, false_and, zero_mul, add_zero, htag]
    change (if Prod.fst ∘ y.val = l then
      ENNReal.ofReal (_ * _) * (‖(item5CenteredChild a mask U i z).2‖ₑ *
        (if keep [some j] then 1 else 0)) else 0).toReal = _
    rw [hloc]
    by_cases hlab : Prod.fst ∘ y.val = l <;> by_cases hm : mask i l <;>
      by_cases ht : keep [some j] <;>
        simp only [hlab, hm, ht, true_and, false_and, and_false, ite_true, ite_false,
          mul_one, mul_zero, enorm_zero, ENNReal.toReal_zero, ENNReal.toReal_mul,
          toReal_enorm]
    exact congrArg (fun w => w * ‖U.regular (a.words i).length l (Prod.snd ∘ y.val)‖)
      (ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hs _) (Real.exp_nonneg _)))
  apply (hasSum_ite_eq y₀ C).congr_fun
  intro y
  rw [hA]
  by_cases hy : y = y₀
  · subst y
    have hz : Prod.snd ∘ y₀.val = 0 := rfl
    have hl : Prod.fst ∘ y₀.val = l := rfl
    rw [ite_eq_left rfl, hz, hl]
    by_cases hd : (a.words i).length ≤ 4
    · have hv := wickSpatialLength_sites_eq_of_degree_le_four hd s hs
        (0 : Fin (a.words i).length → Pt)
      have hdiam : jetPositionDiameter (0 : Fin (a.words i).length → Pt) = 0 := by
        apply le_antisymm _ zero_le
        unfold jetPositionDiameter
        apply Finset.sup_le
        intro _ _
        simp [rgIntegerDisplacement]
      rw [hv, hdiam]
      simp [C]
    · rw [hdegree l 0 (by omega)]
      simp [C, hdegree l 0 (by omega)]
  · rw [ite_eq_right hy]
    split_ifs with h
    · have hx : ¬ ∀ v w, (y.val v).2 = (y.val w).2 := by
        intro he
        apply hy
        apply Subtype.ext
        funext v
        exact Prod.ext (congrFun h.1 v) ((he v p).trans y.property)
      rw [honsite l (Prod.snd ∘ y.val) hx, norm_zero, mul_zero]
    · rfl

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
