-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteCircleMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSitePolynomial
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSitePolynomial
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionProjection
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase

/-! # Positive-degree histories of the native cutoff-zero field order

The connected expansion uses the original site covariance and the retained
map on the selected grid. The free residual quadratic is separate from these
positive connected orders.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

/-- The positive part of a native cutoff-zero logarithmic coefficient is
the signed sum of its original histories with at least two retained slots.
The full connected factorial stays in the history amplitude. -/
theorem physicalT3_uvNativeFieldOrder_eq_positiveHistorySum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ) :
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let J := (∅ : Finset CoefficientRgEdge).image
      (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites 0
    let H := PhysicalTorusOuterHistory J (k + 1) G.modes
    letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) • 1 =
      ∑ h : H, if 2 ≤ physicalT3OuterEmittedDegree h then
        physicalT3OuterEmissionAmplitude F β ξ hT cut G.twist
          (torusFirstStepProjectSources T ∅ X) C L h • physicalT3OuterEmittedWord h
      else 0 := by
  intro X J C L H
  letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  let f := physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1)
  let a := torusFirstStepProjectSources T ∅ X
  let c := physicalT3OuterEmissionAmplitude F β ξ hT cut G.twist a C L (J := J) (k := k+1)
  let pos := vacuumPlanarSpatial_positivePart G.modes
  have hf : f = ∑ h : H, c h • physicalT3OuterEmittedWord h := by
    apply (monomialBasis G.modes).ext_elem
    intro U
    change (monomialBasis G.modes).coord U f = (monomialBasis G.modes).coord U _
    have hs := physicalTorusUVSiteFieldLogOrder_coord_hasSum_history
      F β ξ hT G S O cut r G.sites X 0 k U
    change HasSum (physicalTorusOuterHistoryRow F β ξ hT cut G.twist a C L U (J := J) (k := k+1))
      ((monomialBasis G.modes).coord U f) at hs
    rw [← hs.tsum_eq, tsum_fintype, map_sum]
    exact Finset.sum_congr rfl fun h _ => outerHistoryRow_coord F β ξ hT cut G.twist a C L U h
  have hp : pos f = f - physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) • 1 := by
    rw [show pos f = f - algebraMap ℂ (Algebra G.modes) (grassmannScalarPart G.modes f) from rfl,
      physicalTorusUVSiteFieldLogOrder_scalar_eq_vacuumOrder, Algebra.algebraMap_eq_smul_one]
  rw [← hp, hf, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  let d := physicalT3OuterEmittedDegree h
  let w : Fin d → GeneratorSpace G.modes := fun i => Pi.single (h.2.2.2.2 i) 1
  have hw : physicalT3OuterEmittedWord h = ExteriorAlgebra.ιMulti ℂ d w := rfl
  rw [map_smul, hw]
  change c h • pos (ExteriorAlgebra.ιMulti ℂ d w) =
    if 2 ≤ d then c h • ExteriorAlgebra.ιMulti ℂ d w else 0
  by_cases hd : 2 ≤ d
  · have hs : grassmannScalarPart G.modes (ExteriorAlgebra.ιMulti ℂ d w) = 0 := by
      exact Reference.coord_ιMulti_eq_zero_of_card_ne w (U := ∅) (by simp; omega)
    simp [hd, pos, vacuumPlanarSpatial_positivePart, hs]
  · obtain ⟨u, hu⟩ := physicalT3OuterEmittedDegree_even h
    have hz : d = 0 := by change d = u + u at hu; omega
    have hunit (e : ℕ) (he : e = 0) (v : Fin e → GeneratorSpace G.modes) :
        ExteriorAlgebra.ιMulti ℂ e v = 1 := by
      subst e
      exact ExteriorAlgebra.ιMulti_zero_apply v
    rw [hunit d hz w]
    simp [hd, pos, vacuumPlanarSpatial_positivePart, grassmannScalarPart_eq_augmentation]

/-- Resolve the retained word of every original positive history into
ordered quotient sites on the actual native grid. This finite identity is
the absolute-site readback before pinning and separating image windows. -/
theorem physicalT3_uvNativeFieldOrder_eq_positiveSiteHistorySum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ) :
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let J := (∅ : Finset CoefficientRgEdge).image
      (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites 0
    let H := PhysicalTorusOuterHistory J (k + 1) G.modes
    letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) • 1 =
      ∑ h : H, if 2 ≤ physicalT3OuterEmittedDegree h then
        physicalT3OuterSiteEmission G (physicalNativeShellChart (movingNativeChart O)) h
          (physicalT3OuterEmissionAmplitude F β ξ hT cut G.twist
            (torusFirstStepProjectSources T ∅ X) C L h)
      else 0 := by
  simp only [physicalT3OuterSiteEmission_eq_emittedWord]
  exact physicalT3_uvNativeFieldOrder_eq_positiveHistorySum F β ξ hT G S O cut r k

/-- Both ordinary site logarithms have zero constant connected order.
The deterministic residual quadratic belongs to a separate term. -/
theorem physicalT3_uvNativeFieldOrder_zero
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) :
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 0 = 0 ∧
      physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 0 = 0 := by
  simp [physicalTorusUVSiteFieldLogOrder, physicalTorusUVSiteLogOrder,
    firstSourceOrdinaryLogCoefficient]

end TiltedIsing.Impl.RG.Packet3
