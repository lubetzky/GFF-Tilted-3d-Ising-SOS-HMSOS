-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticTracePinned
public import TiltedIsing.Impl.RG.ReferenceUVTorusMixedSourceDifference
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarProductDifferenceMass
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation

/-! # Signed smoothed product bounds for the transported C.3 coefficients -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The cutoff difference of either ordered mixed source product is
controlled by the signed difference of one transported factor at a
time. The scalar factor is measured after Gaussian smoothing. -/
theorem nativeUVC3TopMixedProduct_difference_mass_le
    (r s : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (κ : ℝ) (hκ : 0 ≤ κ) (χ : Fin 1 → Bool) (χ' : Fin 2 → Bool)
    (α : Fin 2 → Bool × Bool) (j : Fin 2) :
    let v := nativeUVTorusPotential L width hL hw
    let U t n := nativeUVC3TopCoefficient L width hL hw t h n r χ α (.inr 0)
    let V t n := nativeUVC3TopCoefficient L width hL hw t h n s χ'
      (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)
    letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
    let P := referenceUV_torusSourceProductPinned (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) L v (.inl j)
    let Q := referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0) L v (.inl j)
    let B (W : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) :=
      ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂W.variation
    let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
    let Y (W : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) :=
      ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(S W).variation
    let C := B (U top M - U top' M') * Y (V top M) + B (U top' M') * Y (V top M - V top' M')
    B (P (U top M) (V top M) - P (U top' M') (V top' M')) ≤ C ∧
      B (Q (V top M) (U top M) - Q (V top' M') (U top' M')) ≤ C := by
  intro v U V P Q B S Y C
  let α' : Fin 0 → Bool × Bool := Fin.elim0
  have : Nonempty (Fin (r+1)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (s+2)) := ⟨⟨0, by omega⟩⟩
  have hU t n : IsFiniteMeasure (U t n).variation :=
    topCoefficient_finiteVariation L hL width hw hv t h n χ α (.inr 0)
  have hV t n : IsFiniteMeasure (V t n).variation :=
    topCoefficient_finiteVariation L hL width hw hv t h n χ' α' (.inr 1)
  have := hU top M
  have := hU top' M'
  have := hV top M
  have := hV top' M'
  have hu t n : ∀ᵐ x ∂(U t n).variation, x (.inr 0) = 0 :=
    nativeUVC3TopCoefficient_pin_ae L width hL hw hv t h n χ α (.inr 0)
  have hv' t n : ∀ᵐ x ∂(V t n).variation, x (.inr 1) = 0 :=
    nativeUVC3TopCoefficient_pin_ae L width hL hw hv t h n χ' α' (.inr 1)
  exact referenceUV_torusSourceProduct_mixedDifference_weightedVariation_le L κ hκ v hv hev j
    (U top M) (U top' M') (V top M) (V top' M')
    (hu top M) (hu top' M') (hv' top M) (hv' top' M')

/-- The signed scalar product of two transported two-source kernels can
be compared in the smoothed displacement norm, at two upper cutoffs. -/
theorem nativeUVC3TopScalarProduct_difference_smoothedMass_le
    (r s : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (κ : ℝ) (hκ : 0 ≤ κ) (χ χ' : Fin 2 → Bool) (j : Fin 0 ⊕ Fin 2) :
    let v := nativeUVTorusPotential L width hL hw
    let α : Fin 0 → Bool × Bool := Fin.elim0
    let U t n := nativeUVC3TopCoefficient L width hL hw t h n r χ α (.inr 1)
    let V t n := nativeUVC3TopCoefficient L width hL hw t h n s χ' α (.inr 1)
    letI := referenceUV_torusContinuousDensity_finiteVariation L v hv
    let P := referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) L v j
    let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
    let Y (W : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) :=
      ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(S W).variation
    Y (P (U top M) (V top M) - P (U top' M') (V top' M')) ≤
      Y (U top M - U top' M') * Y (V top M) + Y (U top' M') * Y (V top M - V top' M') := by
  intro v α U V P S Y
  have : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (s+2)) := ⟨⟨0, by omega⟩⟩
  have hU t n : IsFiniteMeasure (U t n).variation :=
    topCoefficient_finiteVariation L hL width hw hv t h n χ α (.inr 1)
  have hV t n : IsFiniteMeasure (V t n).variation :=
    topCoefficient_finiteVariation L hL width hw hv t h n χ' α (.inr 1)
  have := hU top M
  have := hU top' M'
  have := hV top M
  have := hV top' M'
  have hu t n : ∀ᵐ x ∂(U t n).variation, x (.inr 1) = 0 :=
    nativeUVC3TopCoefficient_pin_ae L width hL hw hv t h n χ α (.inr 1)
  have hv' t n : ∀ᵐ x ∂(V t n).variation, x (.inr 1) = 0 :=
    nativeUVC3TopCoefficient_pin_ae L width hL hw hv t h n χ' α (.inr 1)
  exact referenceUV_torusSmoothedScalarSourceProduct_difference_le L κ hκ v hv hev j
    (U top M) (U top' M') (V top M) (V top' M')
    (hu top M) (hu top' M') (hv' top M) (hv' top' M')

end TiltedIsing.Impl.Reference
