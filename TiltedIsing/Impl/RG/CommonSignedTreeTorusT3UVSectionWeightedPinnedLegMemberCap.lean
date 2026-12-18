-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedReceiverProfileCap
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedPinnedLegMass
import Mathlib.Tactic

/-! # The selected-member bound for the actual weighted pinned leg

This combines the actual outgoing lift columns with the selected-member receiver profile. The
remaining external profile mass is supplied by the rate-capped first-step selector. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The actual pinned receiving leg has bounded weighted mass when the external lift profile
has bounded mass and the selected-member inverse reserves control the receiver columns. -/
theorem uvPinnedLegNorm_weighted_tsum_le_of_memberCaps_and_externalMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {ε : ConditionalRGDegreeParameter} {b ρ δ Cg Ci' Cg' Cp' : ℝ}
    (hCaps : VacuumPlanarMemberScaleCaps ε s b ρ δ Cint Cg Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci') (hscale : (sourceFastSetup S.family S.member).s0.val = s)
    (hy : ‖(sourceFastSetup S.family S.member).y‖ ≤ s)
    {Rinv : ℝ} (hR : VacuumPlanarMemberInverseReserves
      (sourceFastSetup S.family S.member) O Rinv)
    {a Mext : ℝ} (hr : r ≠ 0) (ha : 0 ≤ a) (hcolumnRate : a * Real.sqrt (Real.sqrt 2) ≤ κ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hCint : 0 ≤ Cint)
    (hExt : firstStepTorusWeightedNorm Γ[T] (a * Real.sqrt (s / 2))
      (torusFirstStepActualExternalQuotientValue (T := T) cut G.twist 0) ≤ Mext)
    (hMext : 0 ≤ Mext) :
    (∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
      ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r x) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt ((s / 2) *
          (uvSectionOwnerDist T 0 x.1 + 1))))) ≤
      ENNReal.ofReal (2 * Fintype.card JetLeg * Mext *
        (Real.exp a * (10 + 12 * Cint))) := by
  have hreceiver (α : JetLeg) :=
    uvPinnedReceiverProfile_le_of_memberCaps G S O ix hC hCaps hCi' hscale hy ha
      hcolumnRate hs hs1 hCint hR α
  have hmass := uvPinnedLegNorm_weighted_tsum_le_of_receiverProfile G S O ix cut r 0
    (a := a) (sc := s / 2) (c₀ := 1) (M := Mext)
    (R := Real.exp a * (10 + 12 * Cint)) hr ha (by positivity) (by norm_num)
    hMext (by positivity) hExt hreceiver
  simpa [uvSectionOwnerProfileWeight] using hmass

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
