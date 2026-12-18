-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldAbsorbedSite
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterAllocations
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumRowSum

/-! # The native connected field orders on original site histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- The actual retained site map after absorption, with the same
colour-ordered lifts and the reciprocals used in the physical action. -/
@[expose] noncomputable def physicalTorusUVRetainedSiteMap {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2) :
    GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace G.modes :=
  let A := movingNativeChart O
  let P := G.projection (physicalNativeShellChart A) (if j = 0 then 0 else 1)
  let R := physicalTorusFieldDiagonalScaling fun i => (physicalTorusUVJetFactor G S O j i)⁻¹
  let f := (firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out G.grid A.shell.p)
  let lift := physicalTorusUVSiteLift cut G.twist r out
  P.comp ((R.comp (G.projection O 0)).comp (f.comp lift))

/-- The native field order from the Gaussian on original sites, with
the physical retained map. The deterministic free determinant and
residual quadratic are independent of the sources. -/
@[expose] noncomputable def physicalTorusUVSiteFieldLogOrder
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) (j : Fin 2) (k : ℕ) :
    Algebra G.modes :=
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let V := physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist J
    (torusFirstStepProjectSources T E X)
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
  let L := physicalTorusUVRetainedSiteMap G S O cut r out j
  firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
    ((externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap) V) k

/-- At either cutoff, each positive order of the actual site field
logarithm is a sum over the original labelled vertices and compatible
histories at that cutoff. The full retained word stays in the row. -/
theorem physicalTorusUVSiteFieldLogOrder_coord_hasSum_history
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (j : Fin 2) (k : ℕ) (U : Finset (Fin (2*G.modes))) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let a := torusFirstStepProjectSources T E X
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
    let L := physicalTorusUVRetainedSiteMap G S O cut r out j
    HasSum (physicalTorusOuterHistoryRow F β ξ hT cut G.twist (J := J) a (k := k+1) C L U)
      ((monomialBasis G.modes).coord U (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r out X j (k+1))) := by
  intro J a C L
  have : Nonempty (Fin (k+1)) := ⟨0⟩
  letI finiteHistories : Fintype (PhysicalTorusOuterHistory J (k+1) G.modes) := by
    unfold PhysicalTorusOuterHistory
    infer_instance
  let M := ExteriorAlgebra.map (LinearMap.id.prod L)
  let Y (p : TorusFirstTreesInput T J) := physicalTorusOuterSiteInput F β ξ hT cut G.twist a p
  let V := physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist J a
  have hseries :
      firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, M (Y p)) =
        firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp M.toLinearMap) V := by
    have hV : (∑ p, M (Y p)) = M V := (map_sum M Y Finset.univ).symm
    rw [hV]
    ext i
    simp only [firstSourceExternalMomentSeries,PowerSeries.coeff_mk,LinearMap.comp_apply,
      AlgHom.toLinearMap_apply,map_pow]
  have hlog : physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r out X j (k+1) =
      ∑ p : Fin (k+1) → TorusFirstTreesInput T J, (((k+1).factorial : ℂ)⁻¹) •
        gaussianCovarianceJointCumulant C (fun i => M (Y (p i))) := by
    rw [firstSourceGaussianTupleCumulant_log_coefficient (m := k+1) C (fun p => M (Y p)),hseries]
    rfl
  convert hasSum_fintype (physicalTorusOuterHistoryRow F β ξ hT cut G.twist (J := J) a C L U) using 1
  rw [hlog,map_sum,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  change (monomialBasis G.modes).coord U
      ((((k+1).factorial : ℂ)⁻¹) • gaussianCovarianceJointCumulant C (fun i => M (Y (p i)))) = _
  rw [map_smul,smul_eq_mul,outerSiteInput_cumulant_coord,torusFirstStep_bbfCoordinateSum_eq_tsum,
    tsum_fintype,← mul_assoc,Finset.mul_sum]
  rfl

/-- Take the repeated source coefficient of a native field order
before lifting its histories. Both labelled source directions can
strike the same endpoint. -/
theorem physicalTorusUVSiteFieldLogOrder_repeated_hasSum_history
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (e : E)
    (j : Fin 2) (k : ℕ) (U : Finset (Fin (2*G.modes))) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
    let L := physicalTorusUVRetainedSiteMap G S O cut r out j
    let row (i : PhysicalTorusOuterHistory J (k+1) G.modes) (X : CoefficientRgFiniteSource E) :=
      physicalTorusOuterHistoryRow F β ξ hT cut G.twist (torusFirstStepProjectSources T E X) C L U i
    HasSum (fun i => coefficientRgSourceTaylorReadout (row i) (fun _ : Fin 2 => e))
      (coefficientRgSourceTaylorReadout (fun X =>
        (monomialBasis G.modes).coord U
          (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r out X j (k+1))) (fun _ : Fin 2 => e)) := by
  intro J C L row
  let I := PhysicalTorusOuterHistory J (k+1) G.modes
  letI finiteHistories : Fintype I := by unfold I PhysicalTorusOuterHistory; infer_instance
  have he : (fun X => (monomialBasis G.modes).coord U
      (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r out X j (k+1))) =
      (fun X => ∑ i : I, row i X) := by
    funext X
    exact (HasSum.tsum_eq
      (physicalTorusUVSiteFieldLogOrder_coord_hasSum_history F β ξ hT G S O cut r out X j k U)).symm.trans
        (tsum_fintype (f := fun i : I => row i X))
  rw [he,repeatedReadout_finset_sum e Finset.univ row]
  · exact hasSum_fintype _
  · intro i _
    exact physicalTorusOuterHistoryRow_analyticAt F β ξ hT cut G.twist C L U i 0

end TiltedIsing.Impl.RG.Packet3

