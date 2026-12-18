-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarSeries
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusScalarSmoothing
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass

/-! # Lifting the transported smoothed quadratic scalar -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The smoothed quadratic in the compact-width statement is the
signed torus convolution, lifted to the centered displacement cell. -/
theorem nativeUVC3TopSmoothed_eq_lifted
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (t : NativeUVC3TopDilation) (M r : ℕ) (χ : Fin 2 → Bool)
    (hv : Continuous (nativeUVTorusPotential L w hL hw)) :
    let v := nativeUVTorusPotential L w hL hw
    letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
    let U := nativeUVC3TopCoefficient L w hL hw t 0 M r χ Fin.elim0 (.inr 1)
    nativeUVC3TopSmoothed L w hL hw t M r χ =
      (referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v) U).map
        (referenceUV_squareCellLift L) := by
  intro v U
  let μ := U.map (referenceUV_torusScalarDisplacement L)
  let vertices : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  letI finiteU : IsFiniteMeasure U.variation :=
    topCoefficient_finiteVariation L hL w hw hv t 0 M χ Fin.elim0 (.inr 1)
  letI finiteV : IsFiniteMeasure ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v).variation :=
    referenceUV_torusContinuousDensity_finiteVariation L v hv
  change (volume.withDensityᵥ (referenceUV_torusSmoothScalarMeasure L v μ)).map _ = _
  congr 1
  rw [← referenceUV_torusScalarConvolution_eq_smoothDensity L v hv μ]
  exact (referenceUV_torusScalarSmoothDisplacement_apply L (volume.withDensityᵥ v) U).symm

/-- The weighted lifted signed difference is bounded by the torus
convolution difference on the same two marked coefficients. -/
theorem nativeUVC3TopSmoothed_difference_lifted_le
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (t t' : NativeUVC3TopDilation) (M M' r : ℕ) (χ : Fin 2 → Bool) (κ : ℝ)
    (hv : Continuous (nativeUVTorusPotential L w hL hw)) :
    (∫⁻ x, ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖)
      ∂(nativeUVC3TopSmoothed L w hL hw t M r χ -
        nativeUVC3TopSmoothed L w hL hw t' M' r χ).variation) ≤
      nativeUVC3TopSmoothedScalarDifferenceOrderMass L w hL hw hv t t' 0 M M' κ r := by
  let v := nativeUVTorusPotential L w hL hw
  letI finiteV : IsFiniteMeasure ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v).variation :=
    referenceUV_torusContinuousDensity_finiteVariation L v hv
  let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
  let U (t : NativeUVC3TopDilation) (M : ℕ) (χ : Fin 2 → Bool) :=
    nativeUVC3TopCoefficient L w hL hw t 0 M r χ Fin.elim0 (.inr 1)
  let lift := referenceUV_squareCellLift L
  rw [nativeUVC3TopSmoothed_eq_lifted L w hL hw t M r χ hv,
    nativeUVC3TopSmoothed_eq_lifted L w hL hw t' M' r χ hv]
  change (∫⁻ x, ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖)
    ∂(VectorMeasure.mapGm lift (S (U t M χ)) -
      VectorMeasure.mapGm lift (S (U t' M' χ))).variation) ≤ _
  rw [← map_sub, ← map_sub]
  let Δ := S (U t M χ - U t' M' χ)
  have hm : (∫⁻ x, ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖) ∂(Δ.map lift).variation) ≤
      ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂Δ.variation := by
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_eq ?_
    rw [lintegral_map (by unfold referenceUV_edgeWeight; fun_prop) (referenceUV_squareCellLift_measurable L)]
    apply lintegral_congr
    intro z
    rw [referenceUV_squareCellLift_norm L hL]
    rfl
  refine hm.trans ?_
  exact Finset.single_le_sum (f := fun c : Fin 2 → Bool =>
      nativeUVC3TopSmoothedScalarMass L κ v hv (U t M c - U t' M' c))
      (fun _ _ => zero_le) (Finset.mem_univ χ)

end TiltedIsing.Impl.Reference
