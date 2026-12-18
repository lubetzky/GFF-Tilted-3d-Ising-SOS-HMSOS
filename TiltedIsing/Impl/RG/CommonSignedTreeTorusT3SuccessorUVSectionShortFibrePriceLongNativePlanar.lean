-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceLongNativeCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberInverses

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Transfer Weak51 PhysicalT3Successor

/-- Recover the joint-member planar reserves at the shell rate fixed by the selector. -/
theorem uvSectionS8JointMemberPlanarReserves_atSelectedRate
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ} {Nseed : ℕ} {H : ℝ}
    {floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude
      planeBudgetCap : ℝ}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y planeExponent planeSpace
      planeDecay planeρ planeRadius planeAmplitude planeBudgetCap) :
    ∃ ρ δ Ci Cg Cp Ci' Cg' Cp' : ℝ,
      VacuumPlanarMemberScaleCaps d.ε s.val b ρ δ Ci Cg Ci' Cg' Cp' ∧
      VacuumPlanarSelectedShellBudgets (P.O d.i d.y)
        (s8LongNativePlanarShellRate ⟨support, d.hSupport⟩) Ci Cg Cp Ci' Cg' Cp' ∧
      VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y)
        (Cp + Cp' + floorRate / 320) := by
  let base := vacuumPlanar_memberScaleCaps_of_supportBound
    ⟨1 / 2, by norm_num, by norm_num⟩ support d.hSupport 1 one_pos
  let inverse := vacuumPlanar_memberInverseReserves_of_supportBound support floorRate
    d.hSupport d.hFloorRate
  have hs : s.val ≤ min (Classical.choose base / 4) (Classical.choose inverse) := by
    simpa only [uvSectionS8JointMemberScaleInverseCap, base, inverse] using d.hScaleCap
  obtain ⟨ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', hPos, _, hRate, _, _, _, _, hCp, _, _, hCp',
    hCapsFor, hShellFor⟩ := Classical.choose_spec (Classical.choose_spec base)
  have hsBase : s.val ≤ Classical.choose base :=
    (hs.trans (min_le_left ..)).trans (by linarith only [hPos])
  have hCaps := vacuumPlanarMemberScaleCaps_of_halfParameter d.ε d.hεHalf
    (hCapsFor s.val b s.property hsBase d.hBstar)
  have hSupport : firstStepFamilyMovingSupportConstant (P.fast d.i).source = support := P.support_eq d.i
  have hFastScale : (P.fast d.i).s₀ = s := rfl
  have hShell := hShellFor (d.i.val) (P.fast d.i) rfl hSupport.le
    (show (P.fast d.i).s₀.val ≤ Classical.choose base from hsBase) d.y (P.O d.i d.y)
    (P.chart d.i d.y)
  have hProduct : firstStepFamilyMovingSupportConstant (P.fast d.i).source *
      (P.fast d.i).s₀.val ≤ P.C.scale := by
    rw [hSupport, hFastScale, ← P.d_eq, ← P.scale_eq]
  have hInside : P.C.scale + max ‖liquidRootPlus d.i.val‖ ‖liquidRootMinus d.i.val‖ < Real.pi := by
    simpa only [P.scale_eq] using P.inside d.i
  have hInv := (Classical.choose_spec inverse).2 P.C s (hs.trans (min_le_right ..))
    d.i.val (P.fast d.i) d.y (P.O d.i d.y) (P.K d.i) P.C.scale rfl hSupport.le hProduct
    hInside hFastScale (P.chart d.i d.y) (P.covariance_eq d.i d.y) d.ε
    (s8LongNativePlanarShellRate ⟨support, d.hSupport⟩) ρ δ Ci Cg Cp Ci' Cg' Cp'
    hRate.le hCp.le hCp'.le hCaps hShell
  exact ⟨ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', hCaps, hShell, hInv⟩

end TiltedIsing.Impl.RG.Packet3
