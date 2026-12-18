-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedPinnedLegFloorRate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowGenMarkov
import Mathlib.Tactic

/-! # The weighted pinned-leg input to the all-orders Markov estimate -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The member-cap estimate supplies the weighted-leg input with its actual
`a ≤ floorRate` side condition. The exponential uses the owner's rooted length and the
all-orders chart scale is `s / 2`. -/
theorem uvWeightedLeg_tsum_le_of_packetMember_caps_and_floorRate
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (r : ℝ)
    {κ s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl
      (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ s' Cint Cgram)
    {ε : ConditionalRGDegreeParameter} {b' ρ δ Cg Ci' Cg' Cp' : ℝ}
    (hCaps : VacuumPlanarMemberScaleCaps ε s' b' ρ δ Cint Cgram Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci') (hscale : (sourceFastSetup S.family S.member).s0.val = s')
    (hy : ‖(sourceFastSetup S.family S.member).y‖ ≤ s')
    {Rinv : ℝ} (hR : VacuumPlanarMemberInverseReserves
      (sourceFastSetup S.family S.member) O Rinv)
    {a : ℝ} (hr : r ≠ 0) (ha : 0 ≤ a)
    (floorRate : {x : ℝ // 0 < x})
    (hFloorRate : floorRate.val * Real.sqrt s' ≤ P.C.externalExponent)
    (hRate : a ≤ floorRate.val)
    (hFastRate : Real.rpow 2 (1 / 4 : ℝ) * a ≤ κ)
    (hs : 0 < s') (hs1 : s' ≤ 1) (hCint : 0 ≤ Cint)
    (q : DressedSourceParameter s.val b) :
    (∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
      uvWeightedLeg G S O ix (P.cut i) r a (s' / 2) 1
        (fun x => uvSectionOwnerDist T 0 x.1) x) ≤
      ENNReal.ofReal (2 * Fintype.card JetLeg * P.C.externalMass *
        (Real.exp a * (10 + 12 * Cint))) := by
  simpa only [uvWeightedLeg] using
    uvPinnedLegNorm_weighted_tsum_le_of_packetMember_caps_and_floorRate P i G S O ix r
      hC hCaps hCi' hscale hy hR hr ha floorRate hFloorRate hRate hFastRate hs hs1 hCint q

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
