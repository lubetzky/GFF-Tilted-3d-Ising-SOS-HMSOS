-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSelectedPlane
import all TiltedIsing.Impl.Reference.NativeUVInputC3MarkedExpansion
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
import TiltedIsing.Impl.RG.ReferencePlanarTorusLift
import TiltedIsing.Impl.RG.ReferenceUVTorusDilationLog
import Mathlib.Tactic

/-! # Exact signed central-cell lift of the transported coefficient

The torus coefficient is the pushforward of the selected density in the
pinned chart, before the Gaussian and scale tails are summed.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem topBandLogDensity_continuous {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (T : ℝ) (v : ReferenceUVSquareTorus T → ℂ)
    (top : NativeUVC3TopDilation) (h M : ℕ)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    Continuous ((referenceUV_bareSelectedCoefficient T v χ s j).bandLogDensity
      (nativeUVC3TopSpatialBand L hL top h M)) := by
  let a := referenceUV_bareSelectedCoefficient T v χ s j
  let C (x : ReferenceUVBarePositions r q) := referenceUV_bandOccurrenceCovariance
    (nativeUVC3TopSpatialBand L hL top h M) a.blackChirality a.whiteChirality
    (a.blackPosition x) (a.whitePosition x)
  change Continuous (a.bandLogDensity _)
  have hfun : a.bandLogDensity (nativeUVC3TopSpatialBand L hL top h M) =
      fun x => gaussianMarkedTreeCoefficient a.occurrences id id (a.retainedProbes 0) (C x) a.monomial := by
    funext x
    exact ReferenceUVSelectedCoefficient.bandLogDensity_eq_markedTree a _ x
  rw [hfun]
  have hC : Continuous C := by
    refine continuous_pi fun i => continuous_pi fun k => ?_
    have hb : Continuous (fun x => a.blackPosition x i) := continuous_apply _
    have hw : Continuous (fun x => a.whitePosition x k) := continuous_apply _
    simp only [C, referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
    split_ifs
    · exact ((nativeUVC3TopSpatialBand_continuous L hL top h M _).comp (hb.sub hw)).neg
    · exact continuous_const
  exact (referenceUV_gaussianMarkedTreeCoefficient_continuous a.occurrences
    (a.retainedProbes 0) a.monomial).comp hC

/-- The ordered, signed torus kernel is the pushforward of the density
used for the finite-cutoff volume limit. The coupling and source
factorials and the retained-site projection are exact. -/
theorem nativeUVC3TopOrderedCoefficient_eq_liftedSelectedDensity {r q f : ℕ}
    [Nonempty (Fin (r+q))] (L w : ℝ) (hL : 0 < L) (hw : 0 < w)
    (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (t : NativeUVC3TopDilation) (h M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    nativeUVC3TopOrderedCoefficient (r := r) L hL (nativeUVTorusPotential L w hL hw)
        t h M χ α j =
      (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) •
        ∑ s ∈ Finset.univ.filter
          (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
            referenceUV_bareRetainedWord χ s = α),
          ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)).withDensityᵥ
            (nativeUVC3TopLiftedSelectedDensity t w L hL h M χ s j)).map
              (referenceUV_reanchor j ∘ fun x i => x (referenceUV_bareOutputSite s i)) := by
  classical
  unfold nativeUVC3TopOrderedCoefficient
  refine congrArg (fun μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ =>
    (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) • μ) ?_
  apply Finset.sum_congr rfl
  intro s _
  let v := nativeUVTorusPotential L w hL hw
  let a := referenceUV_bareSelectedCoefficient L v χ s j
  let k := referenceUV_bareOutputSite s j
  let μ := referenceUV_bareHaarOnLift L k
  let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
  let D := a.bandLogDensity (nativeUVC3TopSpatialBand L hL t h M)
  have hP : Continuous P := barePotential_continuous L v hv
  have hD : Continuous D := topBandLogDensity_continuous L hL L v t h M χ s j
  have hPi : Integrable P μ := bareHaarOnLift_integrable_of_continuous L hL k P hP
  have hPD : Integrable (fun x => P x * D x) μ :=
    bareHaarOnLift_integrable_of_continuous L hL k _ (hP.mul hD)
  have hi : (μ.withDensityᵥ P).Integrable D :=
    barePinnedMeasure_integrable L hL v hv k D hD
  have hd : D = fun x => (monomialBasis a.probeSize).coord a.monomial
      (gaussianCovarianceJointCumulant
        (nativeUVC3TopOccurrenceCovariance L hL t h M a.blackChirality a.whiteChirality
          (a.blackPosition x) (a.whitePosition x))
        (a.occurrences.insertion (gaussianPhysicalSourceVectors id id (a.retainedProbes x)))) := by
    funext x
    unfold D ReferenceUVSelectedCoefficient.bandLogDensity
    exact congrArg ((monomialBasis a.probeSize).coord a.monomial)
      (referenceUV_gaussianPartitionSeries_log_coeff (V := Fin (r+q)) _ _ _)
  have hcell : MeasurableSet (referencePlanar_centralConfigs (r := r) (q := q) L k) := by
    unfold referencePlanar_centralConfigs
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact Metric.isClosed_closedBall.measurableSet
  have hμ : μ = (referencePlanar_barePinnedMeasure k).restrict (referencePlanar_centralConfigs L k) :=
    referencePlanar_torusPinned_eq_restrict L k
  have hProd : (fun x => P x * D x) =
      (fun x => referencePlanar_barePotential (referencePlanar_widthPeriodicLift w L) x *
        (referencePlanar_bareSelection χ s j).bandLogDensity (nativeUVC3TopSpatialBand L hL t h M) x) := by
    have hPotential : P = referencePlanar_barePotential (referencePlanar_widthPeriodicLift w L) := by
      funext x
      unfold P referenceUV_barePotentialDensity referencePlanar_barePotential
      exact Finset.prod_congr rfl fun i _ => congrFun (nativeUVTorusPotential_lift L w hL hw) _
    have hDensity : D = (referencePlanar_bareSelection χ s j).bandLogDensity
        (nativeUVC3TopSpatialBand L hL t h M) :=
      funext fun x => referencePlanar_bareSelection_bandLogDensity L v χ s j _ x
    simp only [hPotential, hDensity]
  change ((μ.withDensityᵥ P).withDensity _ (ContinuousLinearMap.mul ℝ ℂ)).map
      (referenceUV_reanchor j ∘ a.positions) = _
  rw [← hd, referenceUV_withDensityᵥ_mul μ P D hPi hD.measurable hi hPD, hμ,
    referencePlanar_withDensityᵥ_restrict _ hcell, hProd,
    referencePlanar_bareSelection_positions]
  rfl

end TiltedIsing.Impl.Reference
