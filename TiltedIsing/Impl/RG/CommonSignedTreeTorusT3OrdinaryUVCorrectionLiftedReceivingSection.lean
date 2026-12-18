-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPhysicalPlaneReceiver
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionLiftedPairSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterLiftedSiteWord

/-! # Ordered receiving coefficients at the released UV output sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The tested output factor at the original image address is the
principal patch line at the lifted position, times the physical plane
receiving coefficient and its first exits. The phase belongs to the
lifted generator. The ordered receiving label and site stay fixed. -/
theorem uvTaggedReceivingImage_mul_phase_eq_liftedPlane_add_exits
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (cut : TorusFirstStepCutoff) (r : ℝ) (root : HexCoord)
    (i : Fin (Fintype.card X[T])) (q : X[T]) (γ : Γ[T])
    (black : Bool) (ω : Fin 2) (χ : Q[T]) {n k : ℕ} (hk : k ≤ n)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    let o := physicalT3UVMatchedSiteLift T root
    let ho := physicalT3_uvMatchedSiteLift_project T root
    let R := torusFirstStepModeCoordinates
    let c : Fin 2 := if black then 1 else 0
    let p := physicalT3OuterSiteLiftEquiv T c o ho (q, γ)
    ∀ hp : R p ∈ V,
      let z : V := ⟨R p, hp⟩
      let α := if black then jetBlackLabel ω else jetWhiteLabel ω
      let A := physicalNativeShellChart (movingNativeChart O)
      let P := sourceFastSetup S.family S.member
      let keep (D : AdaptedInfraredCutoffData) :=
        coefficientRgRetainedCutoffModes D 0
          (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
      let mode (η : AddChar Q[T] ℂ) := G.grid.symm (ω, η)
      let weight η :=
        if mode η ∈ keep O ∧ mode η ∈ keep A then
          physicalT3UVForwardFourierVolume T black *
            physicalT3AssignedSlotSiteCoefficient G
              (colorSumEquiv G.modes (if black then .inl (mode η) else .inr (mode η))) χ
        else 0
      let wave (η : AddChar Q[T] ℂ) := physicalT3UVModeWave black ω
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (ω, η))
      let K := physicalT3NeumannInsertion (vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix)
        (vacuumPlanarSpatial_windowCompensator P V ix) black
      let a η := -(physicalTorusUVJetFactor G S O 0 (mode η) - 1)
      let l := ix.symm ((α, JetMultiIndex.zero), z)
      let plane j := physicalT3AssignedSiteReadout G (G.projection A 0
        (vacuumPlanarSpatial_gridEmit G O V ix (vacuumPlanarSpatial_jetGenerator ix (ix j)))) α χ
      physicalT3OuterSiteLine cut G.twist r c (o (rgBerezinCoordinateIndex T i)) (o q) γ *
          (absoluteSitePhase (G.flavorTwist O) α z.val *
            (uvTaggedNativeReceivingJet G S O n c q α χ).coeff k) =
        physicalT3OuterSiteLine cut G.twist r c (o (rgBerezinCoordinateIndex T i)) p (0 : Γ[T]) *
          (((K ^ k) *ᵥ plane) l +
            ∑ η, weight η * ∑ j : Fin k, a η ^ (k - (j.val + 1)) *
              (((K ^ j.val) *ᵥ physicalT3UVSectionExit P O ix black (wave η)) l)) := by
  intro o ho R c p hp z α A P keep mode weight wave K a l plane
  have hproj : (torusFirstStepModeQuotientEquiv T).symm (z.val : Q[T]) = q := by
    apply (torusFirstStepModeQuotientEquiv T).injective
    rw [AddEquiv.apply_symm_apply]
    change (R p : Q[T]) = _
    rw [← torusFirstStepModeQuotientEquiv_mk,
      physicalT3OuterSiteLiftEquiv_mk T c o ho (q, γ)]
  rw [physicalT3_outerSiteLine_eq_lifted cut G.twist r c _ o ho (q, γ)]
  refine congrArg (physicalT3OuterSiteLine cut G.twist r c (o (rgBerezinCoordinateIndex T i)) p 0 * ·) ?_
  have h := physicalT3_uvReceivingJet_mul_phase_eq_physicalPlane_add_exits G S O hO hM hC ix
    black ω z χ hk
  dsimp only at h
  rw [hproj] at h
  exact h

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
