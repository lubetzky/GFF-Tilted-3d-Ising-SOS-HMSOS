-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldAbsorbedPhysical
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSitePullback
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVEffectiveGaussian
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import all TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridRetainedHistory

/-! # The compensated physical field action on original patch sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

attribute [local instance] siteVacuumJointRing siteVacuumRing
  siteVacuumExternalSMul siteVacuumJointSMul

private theorem shellMoment_project_input_noise {n d : ℕ}
    (I : Finset (Fin n)) (g : Fin n → ℂ) (hg : ∀ i, i ∉ I → g i = 0)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (X : Algebra n) :
    let Q := finiteVolumeActiveModeProjection I
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id P (ExteriorAlgebra.map Q X) =
      finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id (P.comp Q) X := by
  intro Q
  have h : (LinearMap.id.prod P).comp Q = Q.prod (P.comp Q) := rfl
  unfold finiteVolumeShellMoment at *
  rw [← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,h]
  exact finiteVolumeShellMoment_diagonal_project_noise I g hg (P.comp Q) X

/-- The field-dependent part of the absorbed action uses the very same
covariance on patch sites as the vacuum comparison. The remaining
fields retain the original site lifting, the compensating reciprocals
and both cutoff projections. -/
theorem physicalTorusUVFields_eq_absorbedSite_of_jetFactors
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E)
    (j : Fin 2) (hj : ∀ i, physicalTorusUVJetFactor G S O j i ≠ 0) :
    let A := movingNativeChart O
    let P := G.projection (physicalNativeShellChart A) (if j = 0 then 0 else 1)
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid
    let I := coefficientRgRetainedCutoffModes O 0 q
    let a (i : Fin G.modes) := if i ∈ I then
      witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
        (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) else 0
    let den := physicalTorusUVJetFactor G S O j
    let R := physicalTorusFieldDiagonalScaling fun i => (den i)⁻¹
    let f := (firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out G.grid A.shell.p)
    let lift := physicalTorusUVSiteLift cut G.twist r out
    let K := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
    let Q := bilinearExp G.modes (Matrix.diagonal fun i => a i / den i)
    let Xsite := physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist
      (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (torusFirstStepProjectSources T E X)
    let U := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E X
    (if j = 0 then U else physicalTorusFirstShellMoment G A v U) =
      (∏ i, den i) •
        (ExteriorAlgebra.map P Q *
          finiteVolumeShellMoment K LinearMap.id
            (P.comp ((R.comp (G.projection O 0)).comp (f.comp lift))) (NormedSpace.exp Xsite)) := by
  intro A P q I a den R f lift K Q Xsite U
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let C := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
  let g i := physicalTorusUVIntegratedDiagonal G O j i / den i
  let D := Matrix.diagonal g
  let L : Algebra n →ₐ[ℂ] GaussianExternalAlgebra n d := ExteriorAlgebra.map (LinearMap.id.prod lift)
  let Xsp := lastModeSampledSourceSpatialInput F β ξ hT cut G.twist r out
    (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (torusFirstStepProjectSources T E X)
  have hL : L Xsite = Xsp := physicalTorusUVBareSiteInsertion_map F β ξ hT cut G.twist r out _ _
  have hexp : L (NormedSpace.exp Xsite) = NormedSpace.exp Xsp := by
    have hx := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Xsite).map L
      L.toLinearMap.continuous_of_finiteDimensional
    have hterm (k : ℕ) :
        L (((k.factorial : ℂ)⁻¹) • Xsite ^ k) =
          ((k.factorial : ℂ)⁻¹) • (L Xsite) ^ k := by
      rw [map_smul,map_pow]
    have hs : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (L Xsite) ^ k)
        (L (NormedSpace.exp Xsite)) := (funext hterm) ▸ hx
    rw [hL] at hs
    exact hs.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Xsp)
  let Z := physicalTorusOuterUVPolynomial F β ξ hT G S O cut r out E X
  have hZ : Z = ExteriorAlgebra.map (G.projection O 0)
      (ExteriorAlgebra.map f (finiteVolumeShellMoment C LinearMap.id lift (NormedSpace.exp Xsite))) := by
    unfold finiteVolumeShellMoment
    change ExteriorAlgebra.map ((G.projection O 0).comp f)
      (externalCovarianceFunctional C (NormedSpace.exp Xsp)) = _
    rw [← hexp,← ExteriorAlgebra.map_comp_map,AlgHom.comp_apply]
  have hsupport : ∀ i, i ∉ I → g i = 0 := by
    intro i hi
    rw [show g i = physicalTorusUVIntegratedDiagonal G O j i / den i from rfl,
      physicalTorusUVIntegratedDiagonal_supported G O j i hi,zero_div]
  have hpull := physicalTorusLiftedSiteMoment_eq_add_covariance C D lift f
    (R.comp (G.projection O 0)) _ _
    (physicalTorusUVSiteSlow_eq_colourMap G cut r out A.shell.p) (NormedSpace.exp Xsite)
  have hinput : finiteVolumeShellMoment D LinearMap.id R Z =
      finiteVolumeShellMoment K LinearMap.id ((R.comp (G.projection O 0)).comp (f.comp lift))
        (NormedSpace.exp Xsite) := by
    rw [hZ]
    exact (shellMoment_project_input_noise I g hsupport R _).trans hpull
  have h := physicalTorusUVFields_eq_absorbed_of_jetFactors F β ξ hT G S O cut r out v E X j hj
  change _ = (∏ i, den i) • ExteriorAlgebra.map P
    (Q * finiteVolumeShellMoment D LinearMap.id R Z) at h
  rw [h,hinput,map_mul,finiteVolumeShellMoment_comp_retained K _ P]

end TiltedIsing.Impl.RG.Packet3

