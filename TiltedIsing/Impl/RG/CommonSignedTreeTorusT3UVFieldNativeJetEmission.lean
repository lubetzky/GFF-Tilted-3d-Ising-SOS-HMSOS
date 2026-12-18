-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterOutgoingReadout

/-! # Emit the native quotient jet section in the actual outer site units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- Embed one ordered quotient jet label in its colour block. -/
@[expose] noncomputable def uvFieldNativeSectionVector {T : RGTorusShape} {m : ℕ}
    (ix : Fin m ≃ JetLeg × Q[T]) (l : JetLeg × Q[T]) : GeneratorSpace m :=
  if l.1.1.val % 2 = 0 then blackVector (ix.symm l) else whiteVector (ix.symm l)

/-- The same black and white quotient waves as in the diagonal readback,
as a linear map on section generators before the cutoff. -/
@[expose] noncomputable def uvFieldNativeSectionEmit
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) :
    GeneratorSpace m →ₗ[ℂ] GeneratorSpace G.modes :=
  firstStepGaussianLinearGeneratorMap
    (fun i j => finiteVolumeBBFGridBlack Γ[T] (G.flavorTwist O)
      (finiteVolumeBBFSiteLeg Γ[T] (ix i)) (G.grid j))
    (fun i j => finiteVolumeBBFGridWhite Γ[T] (G.flavorTwist O)
      (finiteVolumeBBFSiteLeg Γ[T] (ix i)) (G.grid j))

/-- Emitting a section basis vector gives the physical site generator
with its derivative label intact. -/
theorem uvFieldNativeSection_emit_vector
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (l : JetLeg × Q[T]) :
    uvFieldNativeSectionEmit G O ix (uvFieldNativeSectionVector ix l) =
      physicalT3SiteGenerator G (movingNativeChart O) l := by
  let site : Fin (Fintype.card (FiniteVolumeBBFGridLeg Γ[T])) ≃ FiniteVolumeBBFGridLeg Γ[T] :=
    (Fintype.equivFin _).symm
  have h := finiteVolumeBBFSiteField_eq_fourierGenerator Γ[T] (G.flavorTwist O) G.grid site l
  dsimp only at h
  change uvFieldNativeSectionEmit G O ix (uvFieldNativeSectionVector ix l) =
    finiteVolumeBBFSiteField Γ[T] (G.flavorTwist O) (finiteVolumeBBFGridField Γ[T] G.grid)
      l.1.1 l.1.2 l.2
  rw [← h]
  by_cases hc : l.1.1.val % 2 = 0
  · simp only [uvFieldNativeSectionEmit, uvFieldNativeSectionVector, hc, ite_true,
      firstStepGaussianLinearGeneratorMap_black, Equiv.apply_symm_apply]
  · simp only [uvFieldNativeSectionEmit, uvFieldNativeSectionVector, hc, ite_false,
      firstStepGaussianLinearGeneratorMap_white, Equiv.apply_symm_apply]

/-- Each original UV output basis vector lifts to its own quotient site,
in the original signed colour units. The lift starts at the zero jet.
The section chains then act on this lift before Fourier emission. -/
theorem uvFieldNativeSection_emit_outerBasis
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (rB rW : ℝ) {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin (2*d)) :
    let x := torusFirstStepModeQuotientEquiv T (out j).1
    let b := (out j).2
    G.projection O 0 (uvFieldNativeSectionEmit G O ix
      (physicalT3OuterOutgoingSiteUnit T G.twist rB rW b •
        ∑ w : Fin 2, uvFieldNativeSectionVector ix
          ((if b then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero), x))) =
      G.projection O 0 (firstBulkDualGeneratorMap G.modes
        (lastModeSpatialGridMap G.twist rB rW out G.grid (movingNativeChart O).shell.p (Pi.single j 1))) := by
  intro x b
  simp only [map_smul, map_sum, uvFieldNativeSection_emit_vector]
  rw [physicalT3_outerOutgoing_basis_eq_siteGenerator]
  simp only [map_smul, map_sum, b, x]

end TiltedIsing.Impl.RG.Packet3
