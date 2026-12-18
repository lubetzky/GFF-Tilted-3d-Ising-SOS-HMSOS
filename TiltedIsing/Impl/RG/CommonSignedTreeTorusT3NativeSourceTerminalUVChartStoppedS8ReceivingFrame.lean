-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51

/-- The cutoff-zero receiving windows can be used on the native comparison
frame when both frames have the same fast family and dressed member. -/
theorem S8SelectorPoint.nativeUVReceivingWindows_of_selectedWindows
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {S : S8Selection F W} {β : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
    (hw : p.Marked) {N : ℕ} {Buv rate : ℝ}
    (hN : N ≤ p.T.scale)
    (hWindows : S8NativeWindowsAt p.hβ p.ξ p.i p.y p.sites hw N Buv rate) :
    PhysicalT3NativeUVReceivingWindows
      (SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)))
      (F.D.slice β) β p.ξ.val p.hT p.G p.frame (S.P.O p.i p.y) (S.P.cut p.i)
      (p.kernel hw) (sourceFastSetup (S.P.fast p.i) p.y)
      S.κ.property.le (lt_of_lt_of_le (by norm_num) S.rho) Buv rate
      (coefficientRgMovingScale S.Cd S.cd β) := by
  obtain ⟨frame, hf, hy, hRead⟩ := hWindows p.hT hN p.shape p.G p.unit
  have hTransfer (other : LastModeMovingCoordinates p.T p.G.twist)
      (hs : other.family = S.P.fast p.i)
      (hm : (hs ▸ other.member : DressedSourceParameter (S.P.fast p.i).s₀.val (S.P.fast p.i).bStar) = p.y) :
      PhysicalT3NativeUVReceivingWindows
        (SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)))
        (F.D.slice β) β p.ξ.val p.hT p.G other (S.P.O p.i p.y) (S.P.cut p.i)
        (p.kernel hw) (sourceFastSetup (S.P.fast p.i) p.y)
        S.κ.property.le (lt_of_lt_of_le (by norm_num) S.rho) Buv rate
        (coefficientRgMovingScale S.Cd S.cd β) := by
    cases frame with
    | mk family member discarded order J q scale hScale =>
      cases other with
      | mk family' member' discarded' order' J' q' scale' hScale' =>
        change family = S.P.fast p.i at hf
        subst family
        change family' = S.P.fast p.i at hs
        subst family'
        change member = p.y at hy
        subst member
        change member' = p.y at hm
        subst member'
        exact hRead
  exact hTransfer p.frame p.hf p.member_eq

end TiltedIsing.Impl.RG.Packet3

end
