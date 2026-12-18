-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedSiteSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedTorusParent
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum

/-! # Original finite torus primitive inputs on the tagged Gaussian section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

attribute [local instance] siteVacuumRing

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- On the restricted primitive window, put each ordinary tag on its original
site input before exponentiating in the finite Gaussian moment. -/
@[expose] noncomputable def physicalT3TaggedTorusSiteActivity
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (X : RGTorusEdgeOrbit T → ℂ)
    (inputs : Finset (TorusFirstTreesInput T J)) (tag : TorusFirstTreesInput T J → ι)
    (t : Option ι → ℂ) : Algebra (Fintype.card Q[T]) :=
  ∑ P : inputs, t (some (tag P.val)) • physicalTorusOuterSiteInput D β ξ hT cut y X P.val

/-- The tagged native connected order is the ordinary connected coefficient
of the finite site Gaussian moment. The covariance and the receiving map can
depend on the compensator tag through the absorbed section. -/
theorem physicalT3_torusTaggedLogOrder_eq_siteActivityCoeff
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (X : RGTorusEdgeOrbit T → ℂ)
    (inputs : Finset (TorusFirstTreesInput T J)) (tag : TorusFirstTreesInput T J → ι)
    {d : ℕ} (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    (L : GeneratorSpace (Fintype.card Q[T]) →ₗ[ℂ] GeneratorSpace d)
    (k : ℕ) (t : Option ι → ℂ) :
    let U := physicalT3TaggedTorusSiteActivity D β ξ hT cut y X inputs tag t
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap
    physicalT3TorusTaggedLogOrder D β ξ hT cut y X inputs tag C L k t =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E U) (k+1) := by
  intro U E
  let M := ExteriorAlgebra.map (LinearMap.id.prod L)
  have hV : (∑ P : inputs, t (some (tag P.val)) •
      M (physicalTorusOuterSiteInput D β ξ hT cut y X P.val)) = M U := by
    simp only [U, physicalT3TaggedTorusSiteActivity, map_sum, map_smul]
  unfold physicalT3TorusTaggedLogOrder
  dsimp only
  rw [hV]
  apply congrArg (fun series => firstSourceOrdinaryLogCoefficient series (k+1))
  ext i
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, E,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, M, map_pow]

/-- Completing the finite primitive window and assigning the ordinary tags
the value one recovers the original bare torus site insertion. -/
theorem physicalT3_taggedTorusSiteActivity_univ_one
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (X : RGTorusEdgeOrbit T → ℂ)
    (tag : TorusFirstTreesInput T J → ι) :
    physicalT3TaggedTorusSiteActivity D β ξ hT cut y X Finset.univ tag (fun _ => 1) =
      physicalTorusUVBareSiteInsertion D β ξ hT cut y J X := by
  classical
  simp only [physicalT3TaggedTorusSiteActivity, one_smul]
  exact (Finset.sum_subtype Finset.univ (fun _ => Iff.rfl)
    (physicalTorusOuterSiteInput D β ξ hT cut y X)).symm

/-- At unit compensator tag the section uses the existing physical site
covariance and retained map, for any polynomial on the original patch. -/
theorem physicalT3_siteSection_moment_eq_physicalAbsorbed_of_jetFactors
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (j : Fin 2) (X : Algebra (Fintype.card Q[T]))
    (hj : ∀ i, physicalTorusUVJetFactor G S O j i ≠ 0) :
    let c := physicalTorusUVIntegratedDiagonal G O j
    let a i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
    let A := movingNativeChart O
    let f := (firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out G.grid A.shell.p)
    let lift := physicalTorusUVSiteLift cut G.twist r out
    let colour := torusFirstStepGeneratorColorEquiv G.modes
    let B i := (colour (f (lift (blackVector i)))).1
    let W i := (colour (f (lift (whiteVector i)))).2
    let emit := (G.projection (physicalNativeShellChart A) (if j = 0 then 0 else 1)).comp
      (G.projection O 0)
    let fast := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
    physicalT3AbsorbedSectionMoment fast (Matrix.diagonal c) (Matrix.diagonal a) B W emit X =
      finiteVolumeShellMoment (physicalTorusUVEffectiveSiteCovariance G S O cut r out j)
        LinearMap.id (physicalTorusUVRetainedSiteMap G S O cut r out j) X := by
  intro c a A f lift colour B W emit fast
  have hden (i : Fin G.modes) : 1 + c i * (1 * a i) ≠ 0 := by
    rw [one_mul]
    exact hj i
  simpa only [physicalTorusUVEffectiveSiteCovariance, physicalTorusUVRetainedSiteMap,
    physicalTorusUVJetFactor, one_smul, one_mul] using
    (physicalT3_taggedSiteSection_moment_eq_of_modeDenominators G S O cut r out j 1 X hden)

end TiltedIsing.Impl.RG.Packet3

