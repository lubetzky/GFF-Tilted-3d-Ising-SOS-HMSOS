-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm

/-! # Connected series in the effective site covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51 Filter
open scoped Topology FirstSourceGaussianBanach

noncomputable local instance siteConnectedJointRing (n d : ℕ) :
    IsTopologicalRing (GaussianExternalAlgebra n d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (GaussianExternalAlgebra n d) inferInstance

private theorem siteGaussian_one {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) :
    gaussianCovarianceFunctional C 1 = 1 := by
  rw [gaussianCovarianceFunctional, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
    gaussianExpectationLinearMap_apply, gaussianExpectation_one]

/-- The free vacuum is the product of the actual mode factors. -/
theorem physicalTorusUVVacuumFunctionals_one_of_factors {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (j : Fin 2)
    (hj : ∀ i, physicalTorusUVJetFactor G S O j i ≠ 0) :
    physicalTorusUVVacuumFunctionals G S O cut r out v j 1 =
      ∏ i, physicalTorusUVJetFactor G S O j i := by
  simpa only [map_one, siteGaussian_one, mul_one] using
    physicalTorusUVVacuumFunctionals_siteLift_of_ne_zero G S O cut r out v j hj 1

/-- The entire normalized moment series at either cutoff equals the
series in the effective covariance, including its constant term. The
absolute connected coefficients can therefore be estimated on the
original labelled site insertion. -/
theorem physicalTorusUVNormalizedMomentSeries_eq_site_of_factors
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (J : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ)
    (j : Fin 2) (hj : ∀ i, physicalTorusUVJetFactor G S O j i ≠ 0) :
    let L := physicalTorusUVVacuumFunctionals G S O cut r out v j
    let V := lastModeSampledSourceSpatialInput F β ξ hT cut G.twist r out J A
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
    let X := physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist J A
    firstSourceExternalMomentSeries (((L 1)⁻¹ • L).toLinearMap) V =
      firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) X := by
  intro L V C X
  let M := ExteriorAlgebra.map (LinearMap.id.prod (physicalTorusUVSiteLift cut G.twist r out))
  have hV : M X = V := physicalTorusUVBareSiteInsertion_map F β ξ hT cut G.twist r out J A
  have hL : L 1 = ∏ i, physicalTorusUVJetFactor G S O j i :=
    physicalTorusUVVacuumFunctionals_one_of_factors G S O cut r out v j hj
  have hLne : L 1 ≠ 0 := by
    rw [hL]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hj i)
  apply PowerSeries.ext
  intro k
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
    ContinuousLinearMap.coe_coe, smul_apply, smul_eq_mul]
  rw [← hV, ← map_pow, show L (M (X ^ k)) = _ from
    physicalTorusUVVacuumFunctionals_siteLift_of_ne_zero G S O cut r out v j hj (X ^ k)]
  rw [← hL, ← mul_assoc (L 1)⁻¹, inv_mul_cancel₀ hLne, one_mul]

/-- A connected mass bound in the effective site covariance gives the
corresponding volume-dependent exponential lower bound for the actual
sourced UV or shell vacuum. The determinant remains in original Fourier
units. Lemma 5.27 [`lem:moving-first-integration`]; Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalTorusUVVacuum_norm_ge_of_siteConnectedMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (j : Fin 2) (hj : ∀ i, physicalTorusUVJetFactor G S O j i ≠ 0) (B : ℝ) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
    let X := physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist
      (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (torusFirstStepProjectSources T E A)
    let c := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) X)
    let Z := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E A
    Summable (fun k => ‖c k‖) → (∑' k, ‖c k‖) ≤ B →
      ‖∏ i, physicalTorusUVJetFactor G S O j i‖ * Real.exp (-B) ≤
        ‖grassmannScalarPart G.modes
          (if j = 0 then Z else physicalTorusFirstShellMoment G (movingNativeChart O) v Z)‖ := by
  intro C X c Z hc hB
  let L := physicalTorusUVVacuumFunctionals G S O cut r out v j
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let a := torusFirstStepProjectSources T E A
  let V := lastModeSampledSourceSpatialInput F β ξ hT cut G.twist r out J a
  have hL : L 1 = ∏ i, physicalTorusUVJetFactor G S O j i :=
    physicalTorusUVVacuumFunctionals_one_of_factors G S O cut r out v j hj
  have hLne : L 1 ≠ 0 := by
    rw [hL]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hj i)
  have hseries :
      firstSourceExternalMomentSeries (((L 1)⁻¹ • L).toLinearMap) V =
        firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) X :=
    physicalTorusUVNormalizedMomentSeries_eq_site_of_factors F β ξ hT G S O cut r out v J a j hj
  have hv : L (NormedSpace.exp V) = grassmannScalarPart G.modes
      (if j = 0 then Z else physicalTorusFirstShellMoment G (movingNativeChart O) v Z) :=
    physicalTorusUVVacuumFunctionals_exp F β ξ hT G S O cut r out v E A j
  have hb : ‖L 1‖ * Real.exp (-B) ≤ ‖L (NormedSpace.exp V)‖ := by
    apply physicalTorusVacuum_norm_ge_of_summable L V hLne B
    · rw [hseries]
      exact hc
    · rw [hseries]
      exact hB
  simpa only [hL, hv] using hb

end TiltedIsing.Impl.RG.Packet3
