-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularHalfGaussianConvolution
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarProductConvolution
import all TiltedIsing.Impl.Reference.C3AnnularHalfGaussianConvolution
import TiltedIsing.Impl.RG.ReferenceUVTorusScalarConvolutionAssoc

/-! # Exact unsmoothed and half-smoothed scalar source products -/

public section

open MeasureTheory Filter Set

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The pinned product in the signed two-source derivative factors into
two half-smoothed displacement measures. Smoothing the same product once
more by the half-width Gaussian puts one half smoothing on the first
child and one full smoothing on the reflected second child. -/
theorem nativeUVTorusScalarSourceProduct_halfVariance_of_pins
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w) (hside : 1 ≤ L)
    (j : Fin 0 ⊕ Fin 2) (μ ν : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hμ : ∀ᵐ x ∂μ.variation, x (.inr 1) = 0)
    (hν : ∀ᵐ y ∂ν.variation, y (.inr 1) = 0) :
    let G := ReferenceUVSquareTorus L
    let v := nativeUVTorusPotential L w hL hw
    let ρ := (volume : Measure G).withDensityᵥ v
    let q := (volume : Measure G).withDensityᵥ
      (nativeUVTorusPotential L (w / Real.sqrt 2) hL (div_pos hw (by positivity)))
    let D := referenceUV_torusScalarDisplacement L
    let P := (referenceUV_torusSourceProductPinned
      (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) L v j μ ν).map D
    let C := referenceUV_torusScalarConvolution L
    let A := μ.map D
    let B := ν.map (fun x => -D x)
    P = C (C q A) (C q B) ∧ C q P = C (C q A) (C ρ B) := by
  intro G v ρ q D P C A B
  have hh : 0 < w / Real.sqrt 2 := div_pos hw (by positivity)
  let K : Set ℝ := {w / Real.sqrt 2, w}
  have hK : IsCompact K := isCompact_singleton.insert _
  have hpos : K ⊆ Ioi 0 := by
    intro a ha
    rcases (show a = w / Real.sqrt 2 ∨ a = w from by simpa [K] using ha) with rfl | rfl
    · exact hh
    · exact hw
  obtain ⟨_,_,_,_,_,_,H⟩ := nativeUVTorusPotential_uniformBounds_on_compact K hK hpos 0 (le_refl 0)
  have hq := (H (w / Real.sqrt 2) (by simp [K]) L hL hside).continuous
  let hv := H w (by simp [K]) L hL hside
  let finρ : IsFiniteMeasure ρ.variation :=
    densityMeasure_finiteVariation volume v
      (hv.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  let finq : IsFiniteMeasure q.variation :=
    densityMeasure_finiteVariation volume _
      (hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  let finA : IsFiniteMeasure A.variation := inferInstanceAs <| IsFiniteMeasure (μ.map D).variation
  let finB : IsFiniteMeasure B.variation := inferInstanceAs <| IsFiniteMeasure (ν.map (fun x => -D x)).variation
  let finBρ : IsFiniteMeasure (C B ρ).variation :=
    referenceUV_torusScalarConvolution_finiteVariation L B ρ
  let finqB : IsFiniteMeasure (C q B).variation :=
    referenceUV_torusScalarConvolution_finiteVariation L q B
  have hP : P = C A (C B ρ) :=
    referenceUV_torusScalarSourceProduct_eq_nestedConvolution L v hv.continuous hv.even j μ ν hμ hν
  have hqρ : C q q = ρ := nativeUVTorusPotential_halfVariance_convolution L w hL hw hside
  have hcomm : C B ρ = C ρ B := referenceUV_torusScalarConvolution_comm L B ρ
  constructor
  · calc
      P = C A (C ρ B) := hP.trans (congrArg (C A) hcomm)
      _ = C A (C q (C q B)) := by
        rw [← hqρ]
        exact congrArg (C A) (referenceUV_torusScalarConvolution_assoc L q q B)
      _ = C (C A q) (C q B) := (referenceUV_torusScalarConvolution_assoc L A q (C q B)).symm
      _ = C (C q A) (C q B) :=
        congrArg (fun X => C X (C q B)) (referenceUV_torusScalarConvolution_comm L A q)
  · calc
      C q P = C q (C A (C B ρ)) := congrArg (C q) hP
      _ = C (C q A) (C B ρ) := (referenceUV_torusScalarConvolution_assoc L q A (C B ρ)).symm
      _ = C (C q A) (C ρ B) := congrArg (C (C q A)) hcomm

end TiltedIsing.Impl.Reference
