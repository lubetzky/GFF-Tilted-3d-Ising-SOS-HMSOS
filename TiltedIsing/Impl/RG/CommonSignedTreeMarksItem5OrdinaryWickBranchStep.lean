-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryCursor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryWickStep

import Mathlib.Tactic

/-! # The inherited ordinary induction with only the branching contribution left -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The inherited ordinary induction after discharging the unary
summand by ordinary primitive shell control. The named remaining
estimate is on the absolute branching output over the common cutoff. -/
theorem addressRemainderChange_ordinary_induction_of_branchMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (hv : D.sampler.Valid D.shell (j + 2)) {κ b c₁ cΓ Ctrim E V : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (htrim₀ : 0 ≤ Ctrim)
    (hz : ‖(Y.history (j + 1)).2‖ ≤ 1 / 96)
    (hh : X.history (j + 1) = Y.history (j + 1))
    (hg : X.paired (j + 1) = Y.paired (j + 1))
    (g : JetKernelOneStepPairingData D.p)
    (S : JetKernelTreeShellControl g κ (infraredScale D.shell (j + 1)) c₁ cΓ)
    (hp : X.paired (j + 1) = rescalePairing g (1 + (X.history (j + 1)).2))
    (hζ : (1 + (X.history (j + 1)).2) ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + (X.history (j + 1)).2‖) + Real.sqrt cΓ / b ≤ 4 / 5)
    (hgap : Ctrim * ((4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) * E + V) ≤
      ((2 : ℝ) ^ (-(3 / 4 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))) * E) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A (r : Item5OrdinaryRow) := (X.addressRemainderChange Y (j + 1) r.slot).cutoffMass F w
    ∀ (htrim : ∀ f : Item5OrdinaryRow → ENNReal,
      Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 (j + 1) f) κ b t t ≤
        ENNReal.ofReal Ctrim * Item5OrdinaryRow.mass f κ b s t)
    (hIH : Item5OrdinaryRow.mass A κ b s s ≤ ENNReal.ofReal E)
    (hBranchMass : X.ordinaryWickMarkMass Y F (j + 1) false κ b τ keep ≤ ENNReal.ofReal V),
    Item5OrdinaryRow.mass
      (fun r => (X.addressRemainderChange Y (j + 2) r.slot).cutoffMass F w) κ b t t ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * E) := by
  intro s t w A htrim hIH hBranchMass
  apply X.addressRemainderChange_ordinary_induction_of_wickMass Y j F τ keep hv κ b Ctrim E
    hκ hb.le hE hz hh htrim hIH
  have hUnary := X.ordinaryWickMarkMass_unary_le_of_shellControl Y F (j + 1) hκ hb τ keep
    hh hg g S hp hζ hreserve
  dsimp only at hUnary
  let a := 4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
  have hSelf : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity [S.gram_pos]
  have hu := hUnary.trans (mul_le_mul_right hIH (ENNReal.ofReal a))
  refine (mul_le_mul_right (add_le_add hu hBranchMass) _).trans ?_
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add (mul_nonneg ha hE) hV,
    ← ENNReal.ofReal_mul htrim₀]
  exact ENNReal.ofReal_le_ofReal hgap

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
