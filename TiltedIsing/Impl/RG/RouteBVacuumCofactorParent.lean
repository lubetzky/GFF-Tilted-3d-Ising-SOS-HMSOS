-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumTestedParent

import TiltedIsing.Impl.RG.RouteBVacuumCovarianceParent
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChannelSum
import Mathlib.Tactic

/-! # Prices on the surviving parent lines of a fresh scalar cofactor -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- Sum the two residual-entry indices of a fresh scalar covariance
cofactor. All surviving parent lines use the new covariance. The leg
factors from those lines and the residual Gram estimate form exactly
the child jet weights, with the activity entirely in the cofactor. -/
theorem packet9_vacuumCofactorBirth_parent_le_testedPivotRows
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (c : Fin (r + 1) → Item5InputComponent) {k : ℕ}
    (hr : k + 1 = vacuumPairs d - h.1.val.toList.length)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2))
    (u : Pt) (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    {κ κWide c₁ cΓ M delta θ : ℝ}
    (hκ : 0 ≤ κ) (hRate : κ * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ delta)
    (hX : D.item5ShellControl j (X.oldPair j) κWide c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κWide c₁ cΓ M)
    (hScaledY : D.item5ShellControl j (Y.toPrimitive.paired j) κWide c₁ cΓ M)
    (hXY : X.RelativePairing Y j κWide c₁ cΓ M delta)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0) :
    let old := X.toPrimitive.replaceBefore Y.toPrimitive j
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (j + 1)
    let L := Item5VacuumRootedLabel.parentOrientations old j d owner z c
    let s := infraredScale D.shell j
    let e := finCongr hr
    let ζ := max ‖1 + (X.history j).2‖ ‖1 + (Y.history j).2‖
    let rel := (‖1 + (Y.history j).2‖ * delta + ‖(Y.history j).2 - (X.history j).2‖) * (cΓ * s)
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
      (‖sineWickCovariance (Y.toPrimitive.paired j).value α β E.1 E.2‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)) / (p * q)
    let T (v : {v : Fin (r + 1) // v ≠ owner 0}) := x.val v.val - x.val (renormalizedAnchorParent G
      (wickSpanningTrees_isTree h.1.property).connected (owner 0) v)
    (∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
      Item5VacuumRootedLabel.parentMass old new j d u ⟨owner, ⟨h, c, .inr (.inr (e a, e b))⟩, z, x⟩ κ) ≤
      ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
        ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ 2 * (rel * (ζ * cΓ * s) ^ k) *
          (∏ i, (L i).elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
          ∏ v, row v (T v)) := by
  intro old new L s e ζ rel G row T
  refine (packet9_vacuumParent_cofactorBirth_le_relativeRows X Y j d owner h z c hr u x hc
    hκ hΓ hM hδ hX hY hXY hζX hζY).trans_eq ?_
  apply congrArg (fun a : ℝ => ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ * ENNReal.ofReal a)
  let q := vacuumPairs d
  let n := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i l => jetKernelOneStepColorRepresentative (d.color i l))) .external
  let a i := (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) i).1
  let B (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let W (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
  let f i := item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (a (B i))
  let g i := item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (a (W i))
  let key := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
  let b v := jetKernelOneStepHistoryBlackEmbedding h.2.val (key v)
  let w v := jetKernelOneStepHistoryWhiteEmbedding h.2.val (key v)
  let p v := f (b v) * g (w v)
  let dR := (∏ i : Fin (k + 1), f (contractionResidualBlack h.2.val (e i))) *
    ∏ i : Fin (k + 1), g (contractionResidualWhite h.2.val (e i))
  let C v :=
    let E := jetKernelOneStepParentEndpoints d.family h (owner 0) d.vacuumPivot (fun i => (z i).1) v (T v)
    ‖sineWickCovariance (Y.toPrimitive.paired j).value
      (wickSineAxis L (B (b v))) (wickSineAxis L (W (w v))) E.1 E.2‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)
  have hrows : (∏ v, C v) = ∏ v, p v * row v (T v) := by
    apply Finset.prod_congr rfl
    intro v _
    have haxes : D.loc = .sine ∧ 0 < j ∨
        wickSineAxis L (B (b v)) = none ∧ wickSineAxis L (W (w v)) = none :=
      (Item5VacuumRootedLabel.parentOrientations_none_of_selected old j d owner z c hc).imp_right
        fun hn => by
          have hb : L (d.family.wordSlotsEquiv.symm (B (b v))).1 = none := hn _
          have hw : L (d.family.wordSlotsEquiv.symm (W (w v))).1 = none := hn _
          simp only [wickSineAxis, hb, hw, Option.bind_none, and_self]
    exact ((packet9_relativeParentRow_removeLegCosts j hRate hWide hθ hθ' h₁ hΓ hM hScaledY
      (q := q) (n := n) d.family h (owner 0) d.vacuumPivot (fun i => (z i).1) v
      (wickSineAxis L (B (b v))) (wickSineAxis L (W (w v))) haxes).1 (T v)).2
  have hcharge : (∏ v, p v) * dR =
      ∏ i, (L i).elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val) := by
    unfold dR
    rw [e.prod_comp (fun i => f (contractionResidualBlack h.2.val i)),
      e.prod_comp (fun i => g (contractionResidualWhite h.2.val i))]
    exact packet9_vacuum_parentLegCosts_eq_childJetWeights d h owner z L (M * s) s
  let gram := ((k + 1 : ℕ) : ℝ) ^ 2 * (rel * (ζ * cΓ * s) ^ k)
  suffices hprod : gram * dR * (∏ v, C v) =
      gram * (∏ i, (L i).elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
        ∏ v, row v (T v) by
    simpa only [gram, dR, C, rel, ζ, s, e, L, q, G, T, mul_assoc,
      jetKernelOneStepParentEndpoints, jetKernelOneStepParentBlackSlot,
      jetKernelOneStepParentWhiteSlot] using hprod
  rw [hrows, Finset.prod_mul_distrib, ← hcharge]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51
end
