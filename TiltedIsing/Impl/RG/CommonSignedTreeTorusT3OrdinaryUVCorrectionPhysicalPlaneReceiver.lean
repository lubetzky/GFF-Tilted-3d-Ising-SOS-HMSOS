-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPhysicalReceivingJet
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldSectionFourier
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVReceivingMultiplier
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReceivingFourier

/-! # The ordered receiving test on the physical plane emission map -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- The actual plane finite-section generator at an arbitrary jet reads
the same charged wave as the torus receiving test. Both projectors act
before the ordered site readout, and the black and white volume factors
occur in their original positions. -/
theorem physicalT3_uvPlaneGridEmit_receiving_eq_maskedWaves
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) {V : Finset Pt} {m : ℕ}
    (ix : Fin m ≃ JetLeg × V) (j : JetLeg × V)
    (black : Bool) (ω : Fin 2) (x : Q[T]) :
    let A := physicalNativeShellChart (movingNativeChart O)
    let α := if black then jetBlackLabel ω else jetWhiteLabel ω
    let keep (D : AdaptedInfraredCutoffData) :=
      coefficientRgRetainedCutoffModes D 0
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
    let mode (χ : AddChar Q[T] ℂ) := G.grid.symm (ω, χ)
    let weight χ :=
      if mode χ ∈ keep O ∧ mode χ ∈ keep A then
        physicalT3UVForwardFourierVolume T black *
          physicalT3AssignedSlotSiteCoefficient G
            (colorSumEquiv G.modes (if black then .inl (mode χ) else .inr (mode χ))) x
      else 0
    physicalT3AssignedSiteReadout G (G.projection A 0 (G.projection O 0
        (vacuumPlanarSpatial_gridEmit G O V ix (vacuumPlanarSpatial_jetGenerator ix j)))) α x =
      ∑ χ, weight χ * physicalT3UVModeWave black ω
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (ω, χ)) (j.1,j.2.val) := by
  intro A α keep mode weight
  let v (l : Fin 4) (χ : AddChar Q[T] ℂ) := finiteVolumeBBFGridField Γ[T] G.grid l χ
  let q (l : Fin 4) (χ : AddChar Q[T] ℂ) :=
    finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (infraredLabelFlavor l, χ)
  let mask (l : Fin 4) (χ : AddChar Q[T] ℂ) : ℂ :=
    if G.grid.symm (infraredLabelFlavor l,χ) ∈ keep O ∧
        G.grid.symm (infraredLabelFlavor l,χ) ∈ keep A then 1 else 0
  have hdiag (l : Fin 4) (χ : AddChar Q[T] ℂ) :
      G.projection A 0 (G.projection O 0 (v l χ)) = mask l χ • v l χ := by
    let i := G.grid.symm (infraredLabelFlavor l, χ)
    change finiteVolumeActiveModeProjection (keep A)
      (finiteVolumeActiveModeProjection (keep O) (v l χ)) = mask l χ • v l χ
    have hv : v l χ = if l.val % 2 = 0 then (Fintype.card Q[T] : ℂ)⁻¹ • blackVector i
        else whiteVector i := rfl
    by_cases hc : l.val % 2 = 0 <;> by_cases hO : i ∈ keep O <;> by_cases hA : i ∈ keep A <;>
      simp [hv, hc, hO, hA, mask, i]
  let p := j.1.1
  let factor (χ : AddChar Q[T] ℂ) :=
    jetLegMultiplier p j.1.2 (q p χ) *
      Complex.exp (Complex.I * ((jetLabelSign p *
        momentumPairing (q p χ) (rgIntegerDisplacement j.2.val) : ℝ) : ℂ))
  have hEmit := vacuumPlanarSpatial_gridEmit_jetGenerator_eq_fourier G O V ix j
  change vacuumPlanarSpatial_gridEmit G O V ix (vacuumPlanarSpatial_jetGenerator ix j) =
    ∑ χ, factor χ • v p χ at hEmit
  rw [hEmit]
  simp only [map_sum, map_smul, hdiag, smul_smul, physicalT3AssignedSiteReadout_sum_smul]
  apply Finset.sum_congr rfl
  intro χ _
  rw [show physicalT3AssignedSiteReadout G (v p χ) α x = _ from uvReadout_gridField G α p χ x]
  by_cases hp : p = α
  · have hα : infraredLabelFlavor α = ω := by
      cases black <;> fin_cases ω <;> decide
    let k := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (ω, χ)
    let slot := colorSumEquiv G.modes (if black then .inl (mode χ) else .inr (mode χ))
    have hphase :
        physicalT3UVModeWave black ω k (j.1,j.2.val) =
          jetLegMultiplier α j.1.2 k * finiteVolumeJetChargeCharacter α k j.2.val := by
      have h := uvZeroJetModeWave_eq_charge black ω k j.2.val
      change physicalT3UVModeWave black ω k ((α, JetMultiIndex.zero), j.2.val) = _ at h
      have hlabel : α = (if black then jetBlackLabel ω else jetWhiteLabel ω) := rfl
      simp only [physicalT3UVModeWave, physicalT3UVModeJet, ite_eq_left hlabel,
        jetLegMultiplier_zero, one_mul] at h
      unfold physicalT3UVModeWave physicalT3UVModeJet
      change (if p = α then jetLegMultiplier p j.1.2 k else 0) * _ = _
      rw [ite_eq_left hp, hp]
      exact congrArg (jetLegMultiplier α j.1.2 k * ·) h
    have hvolume :
        physicalT3UVForwardFourierVolume T black * physicalT3AssignedSlotSiteCoefficient G slot x =
          (Fintype.card Q[T] : ℂ)⁻¹ * finiteVolumeBBFCharge α χ (-x) := by
      cases black <;>
        simp [physicalT3UVForwardFourierVolume, physicalT3AssignedSlotSiteCoefficient, slot, mode, α]
    have hf : factor χ =
        jetLegMultiplier α j.1.2 k * finiteVolumeJetChargeCharacter α k j.2.val := by
      simp only [factor, hp, q, hα, k]
      rfl
    have hm : weight χ = mask p χ *
        (physicalT3UVForwardFourierVolume T black * physicalT3AssignedSlotSiteCoefficient G slot x) := by
      simp only [weight, mask, p, hp, hα, mode, slot, ite_mul, one_mul, zero_mul]
    rw [ite_eq_left hp.symm, hf, hphase, hm, hvolume, hp]
    ring
  · have hh : physicalT3UVModeWave black ω
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (ω,χ)) (j.1,j.2.val) = 0 := by
      unfold physicalT3UVModeWave physicalT3UVModeJet
      change (if p = α then _ else (0 : ℂ)) * _ = 0
      rw [ite_eq_right hp, zero_mul]
    rw [ite_eq_right (Ne.symm hp), hh, mul_zero, mul_zero]

/-- The native tagged receiving coefficient at the fixed zero-jet site
is the coefficient of the physical finite plane reciprocal tested using
its original generator map, plus the signed first exits. The section
index is fixed before the independent outgoing images are summed. -/
theorem physicalT3_uvReceivingJet_mul_phase_eq_physicalPlane_add_exits
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (black : Bool) (ω : Fin 2) (z : V) (x : Q[T]) {n k : ℕ} (hk : k ≤ n) :
    let α := if black then jetBlackLabel ω else jetWhiteLabel ω
    let colour : Fin 2 := if black then 1 else 0
    let q := (torusFirstStepModeQuotientEquiv T).symm (z.val : Q[T])
    let i := ix.symm ((α, JetMultiIndex.zero), z)
    let P := sourceFastSetup S.family S.member
    let A := physicalNativeShellChart (movingNativeChart O)
    let keep (D : AdaptedInfraredCutoffData) :=
      coefficientRgRetainedCutoffModes D 0
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
    let mode (χ : AddChar Q[T] ℂ) := G.grid.symm (ω, χ)
    let weight χ :=
      if mode χ ∈ keep O ∧ mode χ ∈ keep A then
        physicalT3UVForwardFourierVolume T black *
          physicalT3AssignedSlotSiteCoefficient G
            (colorSumEquiv G.modes (if black then .inl (mode χ) else .inr (mode χ))) x
      else 0
    let wave (χ : AddChar Q[T] ℂ) := physicalT3UVModeWave black ω
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (ω, χ))
    let M := physicalT3NeumannInsertion (vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix)
      (vacuumPlanarSpatial_windowCompensator P V ix) black
    let a χ := -(physicalTorusUVJetFactor G S O 0 (mode χ) - 1)
    let plane j := physicalT3AssignedSiteReadout G (G.projection A 0
        (vacuumPlanarSpatial_gridEmit G O V ix (vacuumPlanarSpatial_jetGenerator ix (ix j)))) α x
    absoluteSitePhase (G.flavorTwist O) α z.val *
        (uvTaggedNativeReceivingJet G S O n colour q α x).coeff k =
      ((M ^ k) *ᵥ plane) i +
        ∑ χ, weight χ * ∑ j : Fin k, a χ ^ (k - (j.val + 1)) *
          (((M ^ j.val) *ᵥ physicalT3UVSectionExit P O ix black (wave χ)) i) := by
  intro α colour q i P A keep mode weight wave M a plane
  have hProj : (G.projection A 0).comp (G.projection O 0) = G.projection A 0 :=
    finiteVolumeActiveModeProjection_comp _ _
      (vacuumPlanarSpatial_fieldNativeMask_subset_outer G O 0)
  have htest (j : Fin m) :
      plane j = ∑ χ, weight χ * wave χ (physicalT3CorrectionSectionCoord ix j) := by
    have h := physicalT3_uvPlaneGridEmit_receiving_eq_maskedWaves G O ix (ix j) black ω x
    change physicalT3AssignedSiteReadout G ((G.projection A 0).comp (G.projection O 0)
      (vacuumPlanarSpatial_gridEmit G O V ix (vacuumPlanarSpatial_jetGenerator ix (ix j)))) α x = _ at h
    rw [hProj] at h
    exact h
  have h := physicalT3_uvReceivingJet_mul_phase_eq_section_add_exits G S O hO hR hC ix
    black ω z x hk
  change _ = (∑ χ, weight χ * (((M ^ k) *ᵥ (wave χ ∘ physicalT3CorrectionSectionCoord ix)) i)) + _ at h
  rw [h]
  congr 1
  simp only [Matrix.mulVec, dotProduct, htest, Function.comp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun χ _ => Finset.sum_congr rfl (fun j _ => by ring))

end TiltedIsing.Impl.RG.Packet3
