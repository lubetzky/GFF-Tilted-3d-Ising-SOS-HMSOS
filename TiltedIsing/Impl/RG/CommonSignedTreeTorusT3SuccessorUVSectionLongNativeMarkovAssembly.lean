-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionDatumCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeSpectralInput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceLongNativePlanar
import Mathlib.Tactic

/-! # Weighted-leg input on the selected long-native datum -/

public section

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The analytic fast-line exports selected with the same joint datum.  The exponent `κline` is
the effective line rate (the producer uses `min κline floorRate`); the inverse reserve, diagonal
shell control, spatial summability, source norm, and small-scale clause are kept together because
the fast-line theorem consumes them on one frame. -/
@[expose] def UVSectionLongNativeFastLineData
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    (κline Ci Cg M : ℝ) : Prop :=
  VacuumPlanarMemberInverseReserves (sourceFastSetup d.frame.family d.frame.member) (P.O d.i d.y) M ∧
  Nonempty (JetKernelTreeShellControl (sourceRGShellPairing (P.O d.i d.y)
    (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0)) κline s.val Ci Cg) ∧
  Summable (fun x : ℤ × ℤ => firstIntegrationSpatialWeight
    ((κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s.val / 2)) x *
    ‖dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member x‖) ∧
  ‖(sourceFastSetup d.frame.family d.frame.member).y‖ ≤ s.val ∧
  4 * (Ci * 4 ^ jetMaxOrder) * s.val ≤ 1 / 2

/-- The selected fast-line exports give the all-orders Fourier premise on the joint frame. -/
theorem uvSectionLongNativeFastLine_of_selectedData
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    {κline Ci Cg M a : ℝ}
    (hRate : Real.rpow 2 (1 / 4 : ℝ) * a ≤ κline)
    (hData : UVSectionLongNativeFastLineData d κline Ci Cg M) :
    let Γ := torusFirstStepModePeriodLattice d.T
    let χs := AddChar (HexCoord ⧸ Γ) ℂ
    let symbol := uvTaggedNativeFastSample d.G d.frame (P.O d.i d.y) 1
    let f (q : HexCoord ⧸ Γ) := (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis) : ℂ)⁻¹ *
      ∑ χ : χs, symbol χ * χ (-q)
    let Lfast := firstStepPlanarWeightedNorm
        ((κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s.val / 2))
        (dressedSourceFastSpatialMatrixElement d.frame.family d.frame.member) +
      8 * ((Ci * 4 ^ jetMaxOrder) / (s.val / 2))
    firstStepTorusWeightedNorm Γ (a * Real.sqrt (s.val / 2)) f ≤ Lfast := by
  rcases hData with ⟨hM, ⟨hC⟩, hb, hpar, hsmall⟩
  let hO := uvSectionLongNativeFrameChart_of_binding P d.i d.G (P.O d.i d.y)
    d.y d.frame d.hFrameFamily d.hScale d.hStar d.hFrameMember
  have hscale : (sourceFastSetup d.frame.family d.frame.member).s0.val = s.val := by
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    rfl
  have hpar' : ‖(sourceFastSetup d.frame.family d.frame.member).y‖ ≤
      (sourceFastSetup d.frame.family d.frame.member).s0.val := by
    rw [hscale]
    exact hpar
  have hsmall' : 4 * (Ci * 4 ^ jetMaxOrder) *
      (sourceFastSetup d.frame.family d.frame.member).s0.val ≤ 1 / 2 := by
    rw [hscale]
    exact hsmall
  exact uvTaggedNativeFastSample_allOrdersFast_of_memberExports d.G d.frame (P.O d.i d.y)
    hO hM hC hscale hpar' hsmall' hb (by rfl) hRate

/-- The selected pressure rate fits the source's external Fourier decay on this member. The S-8
selector exports these two inequalities for every selected weight; the first is used for the
weighted receiver row and the second for the fast-line Fourier summability. -/
@[expose] def UVSectionLongNativeExternalRate
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap) : Prop :=
  floorRate * Real.sqrt s.val ≤ P.C.externalExponent ∧
    floorRate * Real.sqrt s.val ≤ P.C.rowExponent

/-- The weighted pinned-leg producer uses the planar shell rate fixed before the member is
selected. This is the exact rate clause exported by the S-8 selector. -/
@[expose] def UVSectionLongNativeWeightedLegRateCap
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap) (a : ℝ) : Prop :=
  Real.rpow 2 (1 / 4 : ℝ) * a ≤ s8LongNativePlanarShellRate ⟨support, d.hSupport⟩

/-- The weighted pinned-leg theorem gives the all-orders input on the joint frame from the
selected shell budgets, the external floor-rate inequality, and the selector's fast-rate cap. -/
theorem uvSectionLongNativeWeightedLeg_of_selectedCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {β : ℝ} {Nseed : ℕ} {H floorRate Cd cd Y : ℝ}
    {planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    {a : ℝ} (ha : 0 ≤ a) (hRate : a ≤ floorRate)
    (hExternal : UVSectionLongNativeExternalRate d)
    (hFast : UVSectionLongNativeWeightedLegRateCap d a) :
    ∃ Bw : ℝ≥0∞,
      (∑' x : QuotientHexVertex (rgPeriodLattice d.T.basis),
        uvWeightedLeg d.G d.frame (P.O d.i d.y) d.nativeIx (P.cut d.i)
          (d.receiverRadius d.hReceiverPoint) a (s.val / 2) 1
          (fun x => uvSectionOwnerDist d.T 0 x.1) x) ≤ Bw := by
  obtain ⟨ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', hCaps, hShell, hInverse⟩ :=
    uvSectionS8JointMemberPlanarReserves_atSelectedRate d
  have hFastRate := hFast
  rcases hShell with ⟨hCorrection, hNative, _, _⟩
  rcases hCorrection with ⟨hC⟩
  rcases hNative with ⟨hNativeControl⟩
  have hCi' : 0 ≤ Ci' := hNativeControl.line_pos.le
  have hScale : (sourceFastSetup d.frame.family d.frame.member).s0.val = s.val := by
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    rfl
  have hY : ‖(sourceFastSetup d.frame.family d.frame.member).y‖ ≤ s.val := by
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    calc
      ‖d.y.val‖ ≤ physicalChartParameterNorm d.y.val := vacuumPlanar_memberParameter_norm_le _
      _ ≤ b * s.val := d.y.property
      _ ≤ s.val := mul_le_of_le_one_left s.property.le d.hBstar
  have hR : VacuumPlanarMemberInverseReserves
      (sourceFastSetup d.frame.family d.frame.member) (P.O d.i d.y)
        (Cp + Cp' + floorRate / 320) := by
    rw [uvSectionLongNativeFrameSetup_eq_packetSource d]
    exact hInverse
  have hs1 : s.val ≤ 1 := hCaps.scale
  have hCframe : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      (s8LongNativePlanarShellRate ⟨support, d.hSupport⟩) s.val Ci Cg := by
    have hchart := P.chart d.i d.y
    have hsmall : (P.fast d.i).s₀.val = s.val := rfl
    have hstar : (P.O d.i d.y).shell.dStar.val = s.val :=
      (congrArg Subtype.val hchart.1).trans hsmall
    have hscale : infraredScale (P.O d.i d.y).shell 0 = s.val := by
      change (P.O d.i d.y).shell.dStar.val / (2 : ℝ) ^ 0 = s.val
      rw [hstar]
      norm_num
    simpa only [hscale] using hC
  have hBw := uvSectionS8JointMemberDatum_hBw_of_packetMemberCaps_and_floorRate d
    hCframe hCaps hCi' hScale hY hR ha hFastRate hExternal.1 hRate s.property hs1
    hC.line_pos.le
  refine ⟨ENNReal.ofReal (2 * Fintype.card JetLeg * P.C.externalMass *
      (Real.exp a * (10 + 12 * Ci))), ?_⟩
  exact hBw

end TiltedIsing.Impl.RG.Packet3
