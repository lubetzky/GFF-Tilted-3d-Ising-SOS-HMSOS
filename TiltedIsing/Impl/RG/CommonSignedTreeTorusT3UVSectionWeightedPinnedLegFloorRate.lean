-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedPinnedLegExternalRate

/-! # Pinned-leg estimate at the selected external rate

The joint selector supplies a positive `floorRate` with
`floorRate * sqrt s ≤ P.C.externalExponent`.  If the Markov rate `a` is at most that selected
rate, the external-profile premise follows at the half scale `s/2` by monotonicity of the square
root and multiplication by nonnegative rates. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The selected floor rate discharges the external-profile side condition for the actual pinned
leg.  The remaining premises are exactly those of the member-cap estimate. -/
theorem uvPinnedLegNorm_weighted_tsum_le_of_packetMember_caps_and_floorRate
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × ((ℤ × ℤ) ⧸ Γ[T])) (r : ℝ)
    {κ s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl
      (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ s' Cint Cgram)
    {ε : ConditionalRGDegreeParameter} {b' ρ δ Cg Ci' Cg' Cp' : ℝ}
    (hCaps : VacuumPlanarMemberScaleCaps ε s' b' ρ δ Cint Cg Ci' Cg' Cp')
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
      ENNReal.ofReal (uvPinnedLegNorm G S O ix (P.cut i) r x) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt ((s' / 2) *
          (uvSectionOwnerDist T 0 x.1 + 1))))) ≤
      ENNReal.ofReal (2 * Fintype.card JetLeg * P.C.externalMass *
        (Real.exp a * (10 + 12 * Cint))) := by
  have hsqrt : Real.sqrt (s' / 2) ≤ Real.sqrt s' := by
    apply Real.sqrt_le_sqrt
    linarith
  have hExternalRate : a * Real.sqrt (s' / 2) ≤ P.C.externalExponent := by
    calc
      a * Real.sqrt (s' / 2) ≤ a * Real.sqrt s' :=
        mul_le_mul_of_nonneg_left hsqrt ha
      _ ≤ floorRate.val * Real.sqrt s' :=
        mul_le_mul_of_nonneg_right hRate (Real.sqrt_nonneg _)
      _ ≤ P.C.externalExponent := hFloorRate
  exact uvPinnedLegNorm_weighted_tsum_le_of_packetMember_caps P i G S O ix r hC hCaps
    hCi' hscale hy hR hr ha hFastRate hExternalRate hs hs1 hCint q

/-- The common S-8 rate can include both the selected resolvent floor and the selected
external-profile cap. The latter cap is stated directly on the same member, so this adapter does
not require the selector to expose an internal inequality it does not return. -/
theorem uvPinnedLegNorm_weighted_tsum_le_of_packetMember_caps_and_commonRate
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × ((ℤ × ℤ) ⧸ Γ[T])) (r : ℝ)
    {κ s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl
      (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ s' Cint Cgram)
    {ε : ConditionalRGDegreeParameter} {b' ρ δ Cg Ci' Cg' Cp' : ℝ}
    (hCaps : VacuumPlanarMemberScaleCaps ε s' b' ρ δ Cint Cg Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci') (hscale : (sourceFastSetup S.family S.member).s0.val = s')
    (hy : ‖(sourceFastSetup S.family S.member).y‖ ≤ s')
    {Rinv : ℝ} (hR : VacuumPlanarMemberInverseReserves
      (sourceFastSetup S.family S.member) O Rinv)
    {a : ℝ} (hr : r ≠ 0) (ha : 0 ≤ a)
    (floorRate : {x : ℝ // 0 < x})
    (_hFloor : a ≤ floorRate.val)
    (hExternalCap : a ≤ P.C.externalExponent / Real.sqrt s')
    (hFastRate : Real.rpow 2 (1 / 4 : ℝ) * a ≤ κ)
    (hs : 0 < s') (hs1 : s' ≤ 1) (hCint : 0 ≤ Cint)
    (q : DressedSourceParameter s.val b) :
    (∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
      ENNReal.ofReal (uvPinnedLegNorm G S O ix (P.cut i) r x) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt ((s' / 2) *
          (uvSectionOwnerDist T 0 x.1 + 1))))) ≤
      ENNReal.ofReal (2 * Fintype.card JetLeg * P.C.externalMass *
        (Real.exp a * (10 + 12 * Cint))) := by
  have hsqrt : 0 < Real.sqrt s' := Real.sqrt_pos.2 hs
  have hExternal : a * Real.sqrt s' ≤ P.C.externalExponent :=
    (le_div_iff₀ hsqrt).mp hExternalCap
  have hHalfSqrt : Real.sqrt (s' / 2) ≤ Real.sqrt s' := by
    apply Real.sqrt_le_sqrt
    linarith
  have hExternalHalf : a * Real.sqrt (s' / 2) ≤ P.C.externalExponent := by
    calc
      a * Real.sqrt (s' / 2) ≤ a * Real.sqrt s' :=
        mul_le_mul_of_nonneg_left hHalfSqrt ha
      _ ≤ P.C.externalExponent := hExternal
  exact uvPinnedLegNorm_weighted_tsum_le_of_packetMember_caps P i G S O ix r hC hCaps
    hCi' hscale hy hR hr ha hFastRate hExternalHalf hs hs1 hCint q

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
