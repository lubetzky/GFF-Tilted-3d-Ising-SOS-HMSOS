-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusLiftQuotient
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic

/-! # Signed transport of the opposite-source trace

The source-contraction bound. On a chart with fixed image indices, the input and
output measures have the same fermion character. The potential is
periodic on the deleted source positions.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

private theorem map_withDensity_equiv
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) (e : X ≃ᵐ Y) (F : Y → ℂ)
    (hF : μ.Integrable (F ∘ e)) :
    ((μ.map e).withDensity F (ContinuousLinearMap.mul ℝ ℂ)) =
      (μ.withDensity (F ∘ e) (ContinuousLinearMap.mul ℝ ℂ)).map e := by
  have hi := (e.measurableEmbedding.integrable_map_vectorMeasure
    (μ := μ) (f := F)).mpr hF
  apply VectorMeasure.ext
  intro A hA
  rw [VectorMeasure.map_apply _ e.measurable hA, VectorMeasure.withDensity_apply hi,
    VectorMeasure.withDensity_apply hF, VectorMeasure.setIntegral_map_equiv hA]
  rfl

private theorem withDensity_smul_measure
    {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X ℂ) (F : X → ℂ)
    (hF : μ.Integrable F) (c : ℝ) :
    ((c • μ).withDensity F (ContinuousLinearMap.mul ℝ ℂ)) =
      c • (μ.withDensity F (ContinuousLinearMap.mul ℝ ℂ)) := by
  apply VectorMeasure.ext
  intro A hA
  rw [VectorMeasure.withDensity_apply (hF.smul_vectorMeasure c), smul_apply,
    VectorMeasure.withDensity_apply hF, VectorMeasure.restrict_smul,
    VectorMeasure.integral_smul_vectorMeasure]

/-- Translation by fixed individual image displacements. -/
@[expose] noncomputable def referenceUV_fixedImageChart {I : Type*}
    (L : ℝ) (a : I → ℤ × ℤ) : (I → ℝ × ℝ) ≃ᵐ (I → ℝ × ℝ) :=
  MeasurableEquiv.addRight (referenceUV_imageDisplacement L ∘ a)

/-- Translation by fixed individual image displacements, relative to
the displacement of the anchor. -/
@[expose] noncomputable def referenceUV_relativeImageChart {I : Type*}
    (L : ℝ) (a : I → ℤ × ℤ) (j : I) : (I → ℝ × ℝ) ≃ᵐ (I → ℝ × ℝ) :=
  MeasurableEquiv.addRight (referenceUV_reanchor j (referenceUV_imageDisplacement L ∘ a))

/-- Under fixed input image shifts the source trace is transported by
the corresponding relative output chart with the same sign. The real
scalar can in particular be the value of the fermion character. -/
theorem referenceUV_torusSourcePairTrace_signedImage_of_integrable {f q : ℕ}
    (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool) (j : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ)
    (a : (Fin f ⊕ Fin (q+2)) → ℤ × ℤ) (c : ℝ)
    (hF : μ.Integrable fun x =>
      (((Finset.univ.filter (fun i => χ i = true)).card + 1 : ℕ) : ℂ) *
      (((Finset.univ.filter (fun i => χ i = false)).card + 1 : ℕ) : ℂ) *
      v (referenceUV_sourcePairDisplacement L x)) :
    referenceUV_torusSourcePairTrace L v χ j (c • μ.map (referenceUV_fixedImageChart L a)) =
      c • (referenceUV_torusSourcePairTrace L v χ j μ).map
        (referenceUV_relativeImageChart L (a ∘ referenceUV_keepSourcePair) j) := by
  let e := referenceUV_fixedImageChart L a
  let e' := referenceUV_relativeImageChart L (a ∘ referenceUV_keepSourcePair) j
  let F := fun (x : (Fin f ⊕ Fin (q+2)) → ℝ × ℝ) =>
    (((Finset.univ.filter (fun i => χ i = true)).card + 1 : ℕ) : ℂ) *
    (((Finset.univ.filter (fun i => χ i = false)).card + 1 : ℕ) : ℂ) *
    v (referenceUV_sourcePairDisplacement L x)
  let B := ContinuousLinearMap.mul ℝ ℂ
  let d := referenceUV_dropSourcePair j
  have hFmap : F ∘ e = F := by
    funext x
    have hx : e x = fun i => x i + 0 + referenceUV_imageDisplacement L (a i) := by
      funext i
      simp [e, referenceUV_fixedImageChart, Pi.add_apply]
    simp only [Function.comp_apply, F, hx, referenceUV_sourcePairDisplacement_add_images]
  have hd : d ∘ e = e' ∘ d := by
    funext x i
    simp only [Function.comp_apply, d, e, e', referenceUV_fixedImageChart,
      referenceUV_relativeImageChart, MeasurableEquiv.coe_addRight, referenceUV_dropSourcePair,
      referenceUV_reanchor, Pi.add_apply]
    abel
  have hm : Measurable d := (referenceUV_reanchor_measurable j).comp
    (Measurable.of_eval fun i => measurable_pi_apply (referenceUV_keepSourcePair i))
  have hi' : μ.Integrable (F ∘ e) := by
    rw [hFmap]
    exact hF
  have hi := (e.measurableEmbedding.integrable_map_vectorMeasure
    (μ := μ) (f := F)).mpr hi'
  change (((c • μ.map e).withDensity F B).map d) =
    c • (((μ.withDensity F B).map d).map e')
  rw [withDensity_smul_measure _ F hi, map_withDensity_equiv μ e F hi', hFmap,
    VectorMeasure.map_smul]
  congr 1
  apply VectorMeasure.ext
  intro A hA
  rw [VectorMeasure.map_apply _ hm hA, VectorMeasure.map_apply _ e.measurable (hm hA),
    VectorMeasure.map_apply _ e'.measurable hA,
    VectorMeasure.map_apply _ hm (e'.measurable hA)]
  change (μ.withDensity F B) ((d ∘ e) ⁻¹' A) = (μ.withDensity F B) ((e' ∘ d) ⁻¹' A)
  rw [hd]

end TiltedIsing.Impl.RG
