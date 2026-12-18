-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteConnected
import Mathlib.Tactic

/-! # Signed physical scalar at the two native cutoffs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach Topology

noncomputable local instance uvConnectedSiteRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance uvConnectedSiteSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- Connected order on the original patch-site carrier. The constant
free determinant is external to this normalized Gaussian series. -/
@[expose] noncomputable def physicalTorusUVSiteLogOrder
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E) (j : Fin 2) (k : ℕ) : ℂ :=
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let X := physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist J
    (torusFirstStepProjectSources T E A)
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
  firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) X) k

/-- The physical unnormalized vacuum is the exact free determinant times
 the exponential of the signed connected orders of the original site
 insertion. This uses the corresponding effective covariance at each
 cutoff, with the source amplitudes projected only once. -/
theorem physicalTorusUVVacuum_eq_exp_siteOrders_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (j : Fin 2) (hj : ∀ i, physicalTorusUVJetFactor G S O j i ≠ 0)
    (hs : Summable (fun k => ‖physicalTorusUVSiteLogOrder F β ξ hT G S O cut r out A j k‖)) :
    let Z := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E A
    grassmannScalarPart G.modes
        (if j = 0 then Z else physicalTorusFirstShellMoment G (movingNativeChart O) v Z) =
      (∏ i, physicalTorusUVJetFactor G S O j i) *
        Complex.exp (∑' k, physicalTorusUVSiteLogOrder F β ξ hT G S O cut r out A j k) := by
  intro Z
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let X := physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist J
    (torusFirstStepProjectSources T E A)
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
  let f := gaussianCovarianceFunctional C
  have hone : f 1 = 1 := by
    rw [show f = gaussianCovarianceFunctional C from rfl, gaussianCovarianceFunctional,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, gaussianExpectationLinearMap_apply,
      gaussianExpectation_one]
  have h := firstSourceFunctional_exp_log_of_summable f.toContinuousLinearMap hone X hs
  rw [show grassmannScalarPart G.modes
      (if j = 0 then Z else physicalTorusFirstShellMoment G (movingNativeChart O) v Z) =
      (∏ i, physicalTorusUVJetFactor G S O j i) * f (NormedSpace.exp X) from
    physicalTorusUVVacuum_eq_siteMoment_of_ne_zero F β ξ hT G S O cut r out v E A j hj]
  congr 1
  rw [Complex.exp_eq_exp_ℂ]
  exact h.symm

/-- The signed scalar increment takes the first-shell site orders with
 positive sign and the UV site orders with negative sign. The two
 mode determinants appear as a ratio independent of the sources. -/
theorem physicalTorusNativeVacuumRatio_eq_siteOrderDifference_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (hj : ∀ j i, physicalTorusUVJetFactor G S O j i ≠ 0)
    (hs : ∀ j, Summable (fun k => ‖physicalTorusUVSiteLogOrder F β ξ hT G S O cut r out A j k‖)) :
    let Z := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E A
    let c j := physicalTorusUVSiteLogOrder F β ξ hT G S O cut r out A j
    let determinant j := ∏ i, physicalTorusUVJetFactor G S O j i
    Summable (fun k => ‖c 1 k - c 0 k‖) ∧
      grassmannScalarPart G.modes (physicalTorusFirstShellMoment G (movingNativeChart O) v Z) /
        grassmannScalarPart G.modes Z =
          (determinant 1 / determinant 0) * Complex.exp (∑' k, (c 1 k - c 0 k)) := by
  intro Z c determinant
  have hu := physicalTorusUVVacuum_eq_exp_siteOrders_of_summable F β ξ hT G S O cut r out v A 0
    (hj 0) (hs 0)
  have hv := physicalTorusUVVacuum_eq_exp_siteOrders_of_summable F β ξ hT G S O cut r out v A 1
    (hj 1) (hs 1)
  refine ⟨((hs 1).add (hs 0)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_sub_le _ _), ?_⟩
  simp only [ite_true] at hu
  simp only [one_ne_zero, ite_false] at hv
  change grassmannScalarPart G.modes Z = determinant 0 * Complex.exp (∑' k, c 0 k) at hu
  change grassmannScalarPart G.modes (physicalTorusFirstShellMoment G (movingNativeChart O) v Z) =
    determinant 1 * Complex.exp (∑' k, c 1 k) at hv
  rw [hu, hv, (hs 1).of_norm.tsum_sub (hs 0).of_norm, Complex.exp_sub, mul_div_mul_comm]

end TiltedIsing.Impl.RG.Packet3

