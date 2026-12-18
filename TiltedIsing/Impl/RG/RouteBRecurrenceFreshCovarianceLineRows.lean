-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceCofactorParent

import TiltedIsing.Impl.RG.RouteBVacuumMarkedLinePrice
import TiltedIsing.Impl.RG.RouteBVacuumTestedParent

/-! # Mixed parent-line bounds on the covariance-marked positive-field branch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Divide the weighted relative parent line by its centered leg prices.
Only the selected covariance difference carries the activity factor, for
both the summed and the source-pinned line estimates. -/
theorem packet9_relativeLineBirth_removeLegCosts
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j : ℕ)
    {κ κWide c₁ cΓ M delta θ : ℝ}
    (hκ : κ ≤ θ * κWide) (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ delta)
    (hX : D.item5ShellControl j (X.oldPair j) κWide c₁ cΓ M)
    (hScaledX : D.item5ShellControl j (X.toPrimitive.paired j) κWide c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.toPrimitive.paired j) κWide c₁ cΓ M)
    (hXY : X.RelativePairing Y j κWide c₁ cΓ M delta)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (h : ChannelIx a)
    (pivot : ∀ i, Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (k : Fin h.1.val.toList.length) (v : {v : Fin (r + 1) // v ≠ root})
    (α β : Option (Fin 2)) (haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none) :
    let s := infraredScale D.shell j
    let key := jetKernelOneStepParentLineIndex h.1.val h.1.property root v
    let b := jetKernelOneStepParentBlackSlot a h root v
    let w := jetKernelOneStepParentWhiteSlot a h root v
    let p := item5CenteredLegCost (M * s) s α (jetKernelOneStepRelativeOccurrence a pivot y b).1
    let q := item5CenteredLegCost (M * s) s β (jetKernelOneStepRelativeOccurrence a pivot y w).1
    let activity := if key = k then ‖1 + (Y.history j).2‖ * delta + ‖(Y.history j).2 - (X.history j).2‖ else 1
    let row t :=
      let E := jetKernelOneStepParentEndpoints a h root pivot y v t
      let f := sineWickCovariance (X.toPrimitive.paired j).value α β E.1 E.2
      let g := sineWickCovariance (Y.toPrimitive.paired j).value α β E.1 E.2
      ‖(if key = k then g - f else if key < k then g else f)‖ *
        jetKernelOneStepLineWeight κ s (E.1.2 - E.2.2)
    let line t := row t / (p * q)
    (∀ t, 0 ≤ line t ∧ row t = (p * q) * line t) ∧
      (Summable line ∧ (∑' t, line t) ≤ activity * (c₁ / s)) ∧
      ∀ t, line t ≤ activity * ((cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) := by
  intro s key b w p q activity row line
  by_cases hkey : key = k
  · simp only [row, line, activity, hkey, ite_true]
    exact packet9_relativePairedParentRow_removeLegCosts X Y j hκ hWide hθ hθ' h₁ hΓ hM hδ hX hXY
        a h root pivot y v α β haxes
  · by_cases hb : key < k
    · simp only [row, line, activity, hkey, hb, ite_false, ite_true, one_mul]
      exact packet9_relativeParentRow_removeLegCosts j hκ hWide hθ hθ' h₁ hΓ hM hY
          a h root pivot y v α β haxes
    · simp only [row, line, activity, hkey, hb, ite_false, one_mul]
      exact packet9_relativeParentRow_removeLegCosts j hκ hWide hθ hθ' h₁ hΓ hM hScaledX
          a h root pivot y v α β haxes

end TiltedIsing.Impl.RG.Weak51
end
