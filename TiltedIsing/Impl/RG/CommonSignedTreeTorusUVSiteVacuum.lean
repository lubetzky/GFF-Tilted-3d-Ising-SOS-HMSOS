-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteInsertion
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # The absorbed torus vacua on the original patch sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable local instance siteVacuumJointRing (n d : ℕ) :
    IsTopologicalRing (GaussianExternalAlgebra n d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (GaussianExternalAlgebra n d) inferInstance

noncomputable local instance siteVacuumRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance siteVacuumExternalSMul (n : ℕ) :
    ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

noncomputable local instance siteVacuumJointSMul (n d : ℕ) :
    ContinuousSMul ℂ (GaussianExternalAlgebra n d) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.jointAlgebra n d).norm_smul_le).continuousSMul

/-- The per-mode free normalization factor of the UV and shell vacua. -/
@[expose] noncomputable def physicalTorusUVJetFactor {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (i : Fin G.modes) : ℂ :=
  1 + physicalTorusUVIntegratedDiagonal G O j i *
    witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)

/-- The site covariance of either vacuum, in the white-row/black-column
patch convention. The correction is the pullback of the absorbed slow
diagonal through the actual lifted field map. -/
@[expose] noncomputable def physicalTorusUVEffectiveSiteCovariance {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2) :
    Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ :=
  let m := G.modes
  let E := physicalTorusUVSiteLift cut G.twist r out
  let f := (firstBulkDualGeneratorMap m).comp
    (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out G.grid (movingNativeChart O).shell.p)
  let C := torusFirstStepGeneratorColorEquiv m
  let B i := (C (f (E (blackVector i)))).1
  let W i := (C (f (E (whiteVector i)))).2
  let g i := physicalTorusUVIntegratedDiagonal G O j i / physicalTorusUVJetFactor G S O j i
  witnessMovingPhysicalSiteCovariance T S.family S.member G.twist +
    Matrix.of fun i k => ∑ a, ∑ b, B i a * Matrix.diagonal g a b * W k b

/-- The deterministic free determinant times the effective site
expectation is exactly either UV vacuum functional on a lifted site
insertion. This is an identity of linear functionals on the full
patch site exterior algebra. -/
theorem physicalTorusUVVacuumFunctionals_siteLift_of_ne_zero {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (j : Fin 2)
    (hj : ∀ i, physicalTorusUVJetFactor G S O j i ≠ 0)
    (X : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    physicalTorusUVVacuumFunctionals G S O cut r out v j
        (ExteriorAlgebra.map (LinearMap.id.prod (physicalTorusUVSiteLift cut G.twist r out)) X) =
      (∏ i, physicalTorusUVJetFactor G S O j i) *
        gaussianCovarianceFunctional (physicalTorusUVEffectiveSiteCovariance G S O cut r out j) X := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let m := G.modes
  let E := physicalTorusUVSiteLift cut G.twist r out
  let f := (firstBulkDualGeneratorMap m).comp
    (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out G.grid (movingNativeChart O).shell.p)
  let C := torusFirstStepGeneratorColorEquiv m
  let B (i : Fin n) := (C (f (E (blackVector i)))).1
  let W (i : Fin n) := (C (f (E (whiteVector i)))).2
  let g i := physicalTorusUVIntegratedDiagonal G O j i / physicalTorusUVJetFactor G S O j i
  let K := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
  rw [physicalTorusUVVacuumFunctionals_eq_absorbed_of_ne_zero G S O cut r out v j _ hj]
  exact congrArg ((∏ i, physicalTorusUVJetFactor G S O j i) * ·) <|
    physicalTorusLiftedSiteVacuum_eq_add_covariance K (Matrix.diagonal g) E f B W
      (physicalTorusUVSiteSlow_eq_colourMap G cut r out (movingNativeChart O).shell.p) X

/-- Exact sourced UV or shell vacuum from the original site insertion.
The covariance is normalized and the determinant is outside the
expectation. Positive source values, including repeated labels under
coefficient extraction, enter through the same bare site polynomial. -/
theorem physicalTorusUVVacuum_eq_siteMoment_of_ne_zero
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (j : Fin 2) (hj : ∀ i, physicalTorusUVJetFactor G S O j i ≠ 0) :
    let Z := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E A
    let X := physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist
      (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (torusFirstStepProjectSources T E A)
    grassmannScalarPart G.modes
        (if j = 0 then Z else physicalTorusFirstShellMoment G (movingNativeChart O) v Z) =
      (∏ i, physicalTorusUVJetFactor G S O j i) *
        gaussianCovarianceFunctional (physicalTorusUVEffectiveSiteCovariance G S O cut r out j)
          (NormedSpace.exp X) := by
  intro Z X
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let L : Algebra n →ₐ[ℂ] GaussianExternalAlgebra n d :=
    ExteriorAlgebra.map (LinearMap.id.prod (physicalTorusUVSiteLift cut G.twist r out))
  have hL : L X = lastModeSampledSourceSpatialInput F β ξ hT cut G.twist r out
      (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (torusFirstStepProjectSources T E A) :=
    physicalTorusUVBareSiteInsertion_map F β ξ hT cut G.twist r out _ _
  have hexp : L (NormedSpace.exp X) = NormedSpace.exp (L X) := by
    have hx := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X).map L
      L.toLinearMap.continuous_of_finiteDimensional
    have hterm (k : ℕ) :
        L (((k.factorial : ℂ)⁻¹) • X ^ k) =
          ((k.factorial : ℂ)⁻¹) • (L X) ^ k := by
      calc
        _ = ((k.factorial : ℂ)⁻¹) • L (X ^ k) :=
          L.toLinearMap.map_smul ((k.factorial : ℂ)⁻¹) (X ^ k)
        _ = _ := congrArg (((k.factorial : ℂ)⁻¹) • ·) (map_pow L X k)
    have hh : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (L X) ^ k) (L (NormedSpace.exp X)) :=
      (funext hterm) ▸ hx
    exact hh.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (L X))
  rw [hL] at hexp
  calc
    _ = physicalTorusUVVacuumFunctionals G S O cut r out v j (L (NormedSpace.exp X)) :=
      (physicalTorusUVVacuumFunctionals_exp F β ξ hT G S O cut r out v E A j).symm.trans
        (congrArg (physicalTorusUVVacuumFunctionals G S O cut r out v j) hexp.symm)
    _ = _ := physicalTorusUVVacuumFunctionals_siteLift_of_ne_zero G S O cut r out v j hj _

end TiltedIsing.Impl.RG.Packet3
