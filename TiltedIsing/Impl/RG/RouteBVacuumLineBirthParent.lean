-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumLineBirthRows

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChannelSum
import Mathlib.Tactic

/-! # Fresh scalar line parent with the leg prices moved to the children -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The parent of an actual fresh scalar line mark contributes its
original scalar normalization and minor Gram price. The complete
parent line costs separate as the product of child jet weights and
the divided pivot rows. -/
theorem packet9_vacuumLineBirth_parent_le_testedPivotRows
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (c : Fin (r + 1) → Item5InputComponent) (k : Fin h.1.val.toList.length)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2))
    (u : Pt) (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    {κ κWide c₁ cΓ M delta θ : ℝ}
    (hκ : 0 ≤ κ) (hRate : κ * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ delta)
    (hX : D.item5ShellControl j (X.oldPair j) κWide c₁ cΓ M)
    (hScaledX : D.item5ShellControl j (X.toPrimitive.paired j) κWide c₁ cΓ M)
    (hScaledY : D.item5ShellControl j (Y.toPrimitive.paired j) κWide c₁ cΓ M)
    (hXY : X.RelativePairing Y j κWide c₁ cΓ M delta) :
    let old := X.toPrimitive.replaceBefore Y.toPrimitive j
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (j + 1)
    let L := Item5VacuumRootedLabel.parentOrientations old j d owner z c
    let s := infraredScale D.shell j
    let key := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e : ForestPair (Fin (r + 1)) => e.val.2) h.1.val
    let row (v : {v : Fin (r + 1) // v ≠ owner 0}) t :=
      let b := jetKernelOneStepParentBlackSlot d.family h (owner 0) v
      let w := jetKernelOneStepParentWhiteSlot d.family h (owner 0) v
      let α := wickSineAxis L b
      let β := wickSineAxis L w
      let y := fun i => (z i).1
      let p := item5CenteredLegCost (M * s) s α (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot y b).1
      let q := item5CenteredLegCost (M * s) s β (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot y w).1
      let E := jetKernelOneStepParentEndpoints d.family h (owner 0) d.vacuumPivot y v t
      let f := sineWickCovariance (X.toPrimitive.paired j).value α β E.1 E.2
      let g := sineWickCovariance (Y.toPrimitive.paired j).value α β E.1 E.2
      (‖(if key v = k then g - f else if key v < k then g else f)‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)) / (p * q)
    let T (v : {v : Fin (r + 1) // v ≠ owner 0}) := x.val v.val - x.val (renormalizedAnchorParent G
      (wickSpanningTrees_isTree h.1.property).connected (owner 0) v)
    Item5VacuumRootedLabel.parentMass old new j d u ⟨owner, ⟨h, c, .inr (.inl k)⟩, z, x⟩ κ ≤
      ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
        ENNReal.ofReal ((cΓ * s) ^ (vacuumPairs d - h.1.val.toList.length) *
          (∏ i, (L i).elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
          ∏ v, row v (T v)) := by
  intro old new L s key G row T
  refine (packet9_vacuumParent_lineBirth_le_relativeRows X Y j d owner h z c k u x hc
    hκ hΓ hM hScaledX).trans_eq ?_
  apply congrArg (fun a : ℝ => ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ * ENNReal.ofReal a)
  let q := vacuumPairs d
  let n := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i l => jetKernelOneStepColorRepresentative (d.color i l))) .external
  let α i := (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) i).1
  let B (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let W (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
  let f i := item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (α (B i))
  let g i := item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (α (W i))
  let b v := jetKernelOneStepHistoryBlackEmbedding h.2.val (key v)
  let w v := jetKernelOneStepHistoryWhiteEmbedding h.2.val (key v)
  let p v := f (b v) * g (w v)
  let dR := (∏ i, f (contractionResidualBlack h.2.val i)) * ∏ i, g (contractionResidualWhite h.2.val i)
  let C (U : JetKernelOneStepPairingData D.p) v e e' :=
    sineWickCovariance U.value (wickSineAxis L (B (b v))) (wickSineAxis L (W (w v))) e e'
  let R v :=
    let E := jetKernelOneStepParentEndpoints d.family h (owner 0) d.vacuumPivot (fun i => (z i).1) v (T v)
    let Xv := C (X.toPrimitive.paired j) v E.1 E.2
    let Yv := C (Y.toPrimitive.paired j) v E.1 E.2
    ‖(if key v = k then Yv - Xv else if key v < k then Yv else Xv)‖ *
      jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)
  have hrows : (∏ v, R v) = ∏ v, p v * row v (T v) := by
    apply Finset.prod_congr rfl
    intro v _
    exact ((packet9_vacuumLineBirth_relativeRows_removeLegCosts X Y j
      hRate hWide hθ hθ' h₁ hΓ hM hδ hX hScaledX hScaledY hXY
      d owner h z c k hc v).1 (T v)).2
  have hcharge : (∏ v, p v) * dR =
      ∏ i, (L i).elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val) :=
    packet9_vacuum_parentLegCosts_eq_childJetWeights d h owner z L (M * s) s
  let gram := (cΓ * s) ^ (q - h.1.val.toList.length)
  change gram * dR * (∏ v, R v) =
    gram * (∏ i, (L i).elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
      ∏ v, row v (T v)
  rw [hrows, Finset.prod_mul_distrib, ← hcharge]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51
end
