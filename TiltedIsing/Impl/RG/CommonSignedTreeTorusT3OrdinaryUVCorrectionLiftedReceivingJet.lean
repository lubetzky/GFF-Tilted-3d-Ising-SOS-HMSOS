-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionLiftedReceivingSection
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompleteSamplerQuotient

/-! # Ordered receiving jets in the lifted physical section -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The section contribution and the signed first exits of one ordered
receiving column. The inverse absolute phase expresses the physical
plane emission in the original quotient generator. The patch still
uses the colour, image and endpoint of the native column. -/
@[expose] noncomputable def uvTaggedLiftedReceivingTerms
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (root : HexCoord)
    (i : Fin (Fintype.card X[T])) (q : X[T]) (γ : Γ[T])
    (black : Bool) (ω : Fin 2) (χ : Q[T]) (k : ℕ)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) : ℂ × ℂ :=
  let o := physicalT3UVMatchedSiteLift T root
  let R := torusFirstStepModeCoordinates
  let c : Fin 2 := if black then 1 else 0
  let p := physicalT3OuterSiteLiftEquiv T c o (physicalT3_uvMatchedSiteLift_project T root) (q, γ)
  if hp : R p ∈ V then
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
    let scale := (absoluteSitePhase (G.flavorTwist O) α z.val)⁻¹ *
      physicalT3OuterSiteLine cut G.twist r c (o (rgBerezinCoordinateIndex T i)) p (0 : Γ[T])
    (scale * (((K ^ k) *ᵥ plane) l),
     scale * ∑ η, weight η * ∑ j : Fin k, a η ^ (k - (j.val + 1)) *
       (((K ^ j.val) *ᵥ physicalT3UVSectionExit P O ix black (wave η)) l))
  else (0, 0)

/-- At a retained lifted receiving site, the original native image
times its coefficient is exactly the plane section term plus its first
exits in the same quotient units. -/
theorem uvTaggedReceivingImage_coeff_eq_liftedTerms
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
    let c : Fin 2 := if black then 1 else 0
    let p := physicalT3OuterSiteLiftEquiv T c o (physicalT3_uvMatchedSiteLift_project T root) (q, γ)
    let α := if black then jetBlackLabel ω else jetWhiteLabel ω
    torusFirstStepModeCoordinates p ∈ V →
    let terms := uvTaggedLiftedReceivingTerms G S O cut r root i q γ black ω χ k ix
    physicalT3OuterSiteLine cut G.twist r c (o (rgBerezinCoordinateIndex T i)) (o q) γ *
      (uvTaggedNativeReceivingJet G S O n c q α χ).coeff k = terms.1 + terms.2 := by
  intro o c p α hp terms
  have h := uvTaggedReceivingImage_mul_phase_eq_liftedPlane_add_exits
    G S O hO hM hC cut r root i q γ black ω χ hk ix hp
  let φ := absoluteSitePhase (G.flavorTwist O) α (torusFirstStepModeCoordinates p)
  have hφ : φ ≠ 0 := absoluteSitePhase_ne_zero _ _ _
  have h := congrArg (φ⁻¹ * ·) h
  change φ⁻¹ * (_ * (φ * _)) = _ at h
  rw [show ∀ x y : ℂ, φ⁻¹ * (x * (φ * y)) = x * y from fun x y => by
    calc
      φ⁻¹ * (x * (φ * y)) = (φ⁻¹ * φ) * (x * y) := by ring
      _ = x * y := by rw [inv_mul_cancel₀ hφ, one_mul]] at h
  dsimp only [p, c, o] at hp
  simp only [terms, uvTaggedLiftedReceivingTerms, dite_eq_left hp]
  dsimp only [φ, α, p, c, o] at h ⊢
  rw [h]
  simp only [mul_add, mul_assoc]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
