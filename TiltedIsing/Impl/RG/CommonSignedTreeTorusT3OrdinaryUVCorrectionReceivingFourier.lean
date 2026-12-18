-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionModeWave
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorExteriorSingleton
import Mathlib.Tactic

/-! # Inverse Fourier readout of the pinned quartic on ordered receiving sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51 PhysicalT3Successor

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- Fourier volume from the forward grid field. The inverse site factor
contains its complementary normalization on the white slot. -/
@[expose] noncomputable def physicalT3UVForwardFourierVolume (T : RGTorusShape) (black : Bool) : ℂ :=
  if black then (Fintype.card Q[T] : ℂ)⁻¹ else 1

private theorem uvZeroJetModeWave_eq_charge
    (black : Bool) (ω : Fin 2) (q : ℝ × ℝ) (x : Pt) :
    let α := if black then jetBlackLabel ω else jetWhiteLabel ω
    physicalT3UVModeWave black ω q ((α, JetMultiIndex.zero), x) =
      finiteVolumeJetChargeCharacter α q x := by
  cases black <;> fin_cases ω <;>
    simp [physicalT3UVModeWave, physicalT3UVModeJet, jetLegMultiplier_zero,
      finiteVolumeJetChargeCharacter, jetLabelSign, jetBlackLabel, jetWhiteLabel,
      rgIntegerDisplacement, momentumPairing] <;>
    congr 2 <;> ring

/-- At an original lifted zero-jet site, the bare sampled plane wave,
its forward normalization and the assigned inverse coefficient give
the corresponding native UV receiving summand. The character of the
absolute lift is independent of the chosen Fourier mode. -/
theorem physicalT3_uvCorrection_zeroJetReceiving_mode_eq
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (black : Bool) (ω : Fin 2)
    (χ : AddChar Q[T] ℂ) (z : Pt) (x : Q[T]) :
    let α := if black then jetBlackLabel ω else jetWhiteLabel ω
    let i := G.grid.symm (ω, χ)
    let slot := colorSumEquiv G.modes (if black then .inl i else .inr i)
    let q := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (ω, χ)
    physicalT3UVForwardFourierVolume T black * physicalT3AssignedSlotSiteCoefficient G slot x *
        physicalT3UVModeWave black ω q ((α, JetMultiIndex.zero), z) =
      absoluteSitePhase (G.flavorTwist O) α z *
        ((Fintype.card Q[T] : ℂ)⁻¹ * finiteVolumeBBFCharge α χ ((z : Q[T]) - x)) := by
  intro α i slot q
  have hα : infraredLabelFlavor α = ω := by
    cases black <;> fin_cases ω <;> decide
  have hτ : ∀ f y, ‖G.flavorTwist O f y‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p (physicalTorusBoundary G)
      (fun y => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm])
  have hw : physicalT3UVModeWave black ω q ((α, JetMultiIndex.zero), z) =
      absoluteSitePhase (G.flavorTwist O) α z * finiteVolumeBBFCharge α χ (z : Q[T]) := by
    rw [uvZeroJetModeWave_eq_charge]
    simpa only [hα] using chargedAbsoluteSite_eq_quotient (T := T) (G.flavorTwist O) hτ α χ z
  rw [hw, sub_eq_add_neg, AddChar.map_add_eq_mul]
  have hsite :
      physicalT3UVForwardFourierVolume T black * physicalT3AssignedSlotSiteCoefficient G slot x =
        (Fintype.card Q[T] : ℂ)⁻¹ * finiteVolumeBBFCharge α χ (-x) := by
    cases black <;>
      simp [physicalT3UVForwardFourierVolume, physicalT3AssignedSlotSiteCoefficient, slot, i, α]
  rw [hsite]
  ring

/-- Summing the same mode on a complete receiving fibre gives the
native masked quotient receiving coefficient and the phase of the
original lifted site. This uses the two physical masks even at a
singular unit twist. -/
theorem physicalT3_uvCorrection_zeroJetReceiving_sum_eq
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (black : Bool) (ω : Fin 2) (z : Pt) (x : Q[T]) :
    let α := if black then jetBlackLabel ω else jetWhiteLabel ω
    let colour : Fin 2 := if black then 1 else 0
    let q := (torusFirstStepModeQuotientEquiv T).symm (z : Q[T])
    (∑ χ : AddChar Q[T] ℂ,
      let i := G.grid.symm (ω, χ)
      let slot := colorSumEquiv G.modes (if black then .inl i else .inr i)
      let p := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (ω, χ)
      (physicalT3UVForwardFourierVolume T black * physicalT3AssignedSlotSiteCoefficient G slot x) *
        (physicalT3UVModeWave black ω p ((α, JetMultiIndex.zero), z) *
          physicalT3UVReceivingMultiplier G S O 0 i)) =
      absoluteSitePhase (G.flavorTwist O) α z *
        physicalT3UVReceivingCoefficient G S O 0 colour q α x := by
  intro α colour q
  have hα : infraredLabelFlavor α = ω := by
    cases black <;> fin_cases ω <;> decide
  have hcolour : α = (if colour = 0 then jetWhiteLabel ω else jetBlackLabel ω) := by
    cases black <;> rfl
  have hq : torusFirstStepModeQuotientEquiv T q = (z : Q[T]) :=
    Equiv.apply_symm_apply _ _
  have hr : physicalT3UVReceivingCoefficient G S O 0 colour q α x =
      (Fintype.card Q[T] : ℂ)⁻¹ * ∑ χ : AddChar Q[T] ℂ,
        physicalT3UVReceivingMultiplier G S O 0 (G.grid.symm (ω, χ)) *
          finiteVolumeBBFCharge α χ ((z : Q[T]) - x) := by
    rw [physicalT3_uvReceivingCoefficient_eq_fourier G S O 0 colour q α x]
    simp only [hα, hq, ite_eq_left hcolour]
    rfl
  simp only [hr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  rw [← mul_assoc, physicalT3_uvCorrection_zeroJetReceiving_mode_eq G O black ω χ z x]
  ring

end TiltedIsing.Impl.RG.Packet3
