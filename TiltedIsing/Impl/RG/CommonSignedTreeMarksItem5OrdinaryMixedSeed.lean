-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MixedBudgets
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryInitialAddressMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible

/-! # The tagged and untagged ordinary seeds for the mixed prefixes -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- At the initial cutoff every mixed cursor has a joined ordinary
mass bounded by its endpoint activity. The restricted seed is zero
when the endpoint is excluded and retains the activity (q) otherwise. -/
theorem ordinaryMixedSeed_le_of_admissible {D : KernelChart}
    {X Y : Item5PrescribedExpansion D}
    {κ κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q : ℝ} {J : ℕ}
    (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hY : Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (tags : Set (Option ℕ))
    (hTX : X.OrdinaryEndpointBudget κWide bWide J tags q)
    (hTY : Y.OrdinaryEndpointBudget κWide bWide J tags q)
    (hb : 0 ≤ b) (hbb : b ≤ bWide) (hτ : 0 ≤ τ)
    (hspace : κ + 12 * τ ≤ κWide)
    (cursor : ℕ) (F : Item5Cutoff) (tag : Bool) :
    let Z := X.toPrimitive.replaceBefore Y.toPrimitive cursor
    let s := infraredScale D.shell 0
    let keep : List (Option ℕ) → Prop :=
      if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
    Item5OrdinaryRow.mass (fun r => (Z.addressRemainder 0 r.slot).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s ≤
        ENNReal.ofReal (if tag then q else δ) := by
  classical
  intro Z s keep
  let P := X.replaceBefore Y cursor
  have hP := admissible_replaceBefore hX hY cursor
  have hTag := ordinaryEndpointBudget_replaceBefore hTX hTY cursor
  have hZ : P.toPrimitive = Z := toPrimitive_replaceBefore X Y cursor
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  refine (Z.addressRemainder_zero_ordinary_mass_le F keep hτ hspace).trans ?_
  by_cases hk : keep [none]
  · rw [ite_eq_left hk, ← hZ]
    refine (joinedEndpoint_le_of_degree P.toPrimitive.ordinary hb hbb hs).trans ?_
    cases tag
    · exact hP.2.1
    · apply hTag.1
      simpa [keep] using hk
  · rw [ite_eq_right hk]
    exact bot_le

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
