-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import TiltedIsing.Impl.RG.ReferencePlanarBareGaussianFold
import TiltedIsing.Impl.RG.ReferencePlanarWidthGaussian
import TiltedIsing.Impl.RG.ReferenceUVTorusScalarProductConvolution

/-! # The whole-plane Gaussian pushes forward to the torus smoothing measure -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- In the original length units the normalized plane Gaussian pushes
forward to the same periodized density used for the smoothed scalar. -/
theorem nativeUVC3TopGaussian_map_eq_torus
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w) (hside : w ≤ L)
    (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (hev : ∀ z, nativeUVTorusPotential L w hL hw (-z) = nativeUVTorusPotential L w hL hw z) :
    (volume.withDensityᵥ (referencePlanar_widthPotential w)).map (referenceUV_toSquareTorus L) =
      volume.withDensityᵥ (nativeUVTorusPotential L w hL hw) := by
  let q := referenceUV_toSquareTorus L
  let v := nativeUVTorusPotential L w hL hw
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  have hq : Measurable q := referenceUV_toSquareTorus_measurable L
  have hP := referencePlanar_widthPotential_integrable w hw.ne'
  have hT : Integrable (v ∘ q) m :=
    (referenceUV_squareCell_measurePreserving L).integrable_comp_of_integrable
      (hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hpush : (m.withDensityᵥ (v ∘ q)).map q = volume.withDensityᵥ v := by
    have he (x : ℝ × ℝ) : v (q (-x)) = (v ∘ q) x := by
      change v (-q x) = v (q x)
      exact hev (q x)
    have H := referenceUV_torusPotentialEdge_map L v hv hev
    change (m.withDensityᵥ (fun x => v (q (-x)))).map q = volume.withDensityᵥ v at H
    exact (congrArg (fun g => (m.withDensityᵥ g).map q) (funext he)).symm.trans H
  rw [← hpush]
  ext S hS
  rw [VectorMeasure.map_apply _ hq hS, VectorMeasure.map_apply _ hq hS,
    withDensityᵥ_apply hP (hq hS), withDensityᵥ_apply hT (hq hS)]
  let test := S.indicator (fun _ : ReferenceUVSquareTorus L => (1 : ℂ))
  have htest : Measurable test := measurable_const.indicator hS
  have hbound (z : ReferenceUVSquareTorus L) : ‖test z‖ ≤ 1 := by
    by_cases hx : z ∈ S <;> simp [test, hx]
  have hp (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
      (q ⁻¹' S).indicator f x = f x*test (q x) := by
    by_cases hx : q x ∈ S <;> simp [test,hx]
  rw [← integral_indicator (hq hS), ← integral_indicator (hq hS)]
  simp_rw [hp]
  have hpot (x : ℝ × ℝ) : (v ∘ q) x = referencePlanar_widthPeriodicLift w L x :=
    congrFun (nativeUVTorusPotential_lift L w hL hw) x
  simp_rw [hpot]
  exact (referencePlanar_p115_bareGaussian_integral_fold w L hw hside test htest 1 hbound).symm

end TiltedIsing.Impl.Reference
