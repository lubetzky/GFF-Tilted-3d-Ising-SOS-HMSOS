-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumMarkedLinePrice
public import TiltedIsing.Impl.RG.RouteBVacuumTestedParent

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChannelSum
import Mathlib.Tactic

/-! # The mixed prices along the complete fresh scalar line history -/

public section

open Classical TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51

/-- In the original scalar history of a fresh line birth, the lines
before the selected edge are new, the selected edge is the signed
difference and all later lines are old. Their normalized pivot
bounds charge the activity only on the selected edge. -/
theorem packet9_vacuumLineBirth_relativeRows_removeLegCosts
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    {κ κWide c₁ cΓ M delta θ : ℝ}
    (hκ : κ ≤ θ * κWide) (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ delta)
    (hX : D.item5ShellControl j (X.oldPair j) κWide c₁ cΓ M)
    (hScaledX : D.item5ShellControl j (X.toPrimitive.paired j) κWide c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.toPrimitive.paired j) κWide c₁ cΓ M)
    (hXY : X.RelativePairing Y j κWide c₁ cΓ M delta)
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (c : Fin (r + 1) → Item5InputComponent) (k : Fin h.1.val.toList.length)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2))
    (v : {v : Fin (r + 1) // v ≠ owner 0}) :
    let old := X.toPrimitive.replaceBefore Y.toPrimitive j
    let L := Item5VacuumRootedLabel.parentOrientations old j d owner z c
    let s := infraredScale D.shell j
    let key := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0) v
    let b := jetKernelOneStepParentBlackSlot d.family h (owner 0) v
    let w := jetKernelOneStepParentWhiteSlot d.family h (owner 0) v
    let α := wickSineAxis L b
    let β := wickSineAxis L w
    let y := fun i => (z i).1
    let p := item5CenteredLegCost (M * s) s α (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot y b).1
    let q := item5CenteredLegCost (M * s) s β (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot y w).1
    let activity := if key = k then ‖1 + (Y.history j).2‖ * delta + ‖(Y.history j).2 - (X.history j).2‖ else 1
    let row t :=
      let E := jetKernelOneStepParentEndpoints d.family h (owner 0) d.vacuumPivot y v t
      let f := sineWickCovariance (X.toPrimitive.paired j).value α β E.1 E.2
      let g := sineWickCovariance (Y.toPrimitive.paired j).value α β E.1 E.2
      ‖(if key = k then g - f else if key < k then g else f)‖ *
        jetKernelOneStepLineWeight κ s (E.1.2 - E.2.2)
    let line t := row t / (p * q)
    (∀ t, 0 ≤ line t ∧ row t = (p * q) * line t) ∧
      (Summable line ∧ (∑' t, line t) ≤ activity * (c₁ / s)) ∧
      ∀ t, line t ≤ activity * ((cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) := by
  intro old L s key b w α β y p q activity row line
  have haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none :=
    (Item5VacuumRootedLabel.parentOrientations_none_of_selected old j d owner z c hc).imp_right
      (fun h => by
        have hb : L (d.family.wordSlotsEquiv.symm b).1 = none := h _
        have hw : L (d.family.wordSlotsEquiv.symm w).1 = none := h _
        simp only [α, β, wickSineAxis, hb, hw, Option.bind_none, and_self])
  let n := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i l => jetKernelOneStepColorRepresentative (d.color i l))) .external
  by_cases hkey : key = k
  · simpa only [row, line, activity, hkey, ite_true] using
      packet9_relativePairedParentRow_removeLegCosts X Y j hκ hWide hθ hθ' h₁ hΓ hM hδ hX hXY
        (q := vacuumPairs d) (n := n) d.family h (owner 0) d.vacuumPivot y v α β haxes
  · by_cases hb : key < k
    · simpa only [row, line, activity, hkey, hb, ite_false, ite_true, one_mul] using
        packet9_relativeParentRow_removeLegCosts j hκ hWide hθ hθ' h₁ hΓ hM hY
          (q := vacuumPairs d) (n := n) d.family h (owner 0) d.vacuumPivot y v α β haxes
    · simpa only [row, line, activity, hkey, hb, ite_false, one_mul] using
        packet9_relativeParentRow_removeLegCosts j hκ hWide hθ hθ' h₁ hΓ hM hScaledX
          (q := vacuumPairs d) (n := n) d.family h (owner 0) d.vacuumPivot y v α β haxes

end TiltedIsing.Impl.RG.Weak51
end
