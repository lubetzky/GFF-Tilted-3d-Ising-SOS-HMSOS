-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSignedTrace
import Mathlib.Tactic

/-! # Signed transport of the opposite-source product

The source product of the coupling-derivative identity. In a chart with fixed image indices each factor
contributes its own sign. The two deleted source coordinates contribute
no twist. Re-pinning subtracts the image displacement of the new anchor.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem prod_map_smul
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (e : X ≃ᵐ X) (d : Y ≃ᵐ Y) (a b : ℂ) :
    (a • μ.map e).prod (b • ν.map d) (ContinuousLinearMap.mul ℝ ℂ) =
      (a*b) • (μ.prod ν (ContinuousLinearMap.mul ℝ ℂ)).map (e.prodCongr d) := by
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro A B hA hB
  rw [smul_apply, VectorMeasure.map_apply _ (e.prodCongr d).measurable (hA.prod hB)]
  change _ • (μ.prod ν _ ((e ⁻¹' A) ×ˢ (d ⁻¹' B))) = _
  rw [VectorMeasure.prod_apply, smul_apply, smul_apply,
    VectorMeasure.map_apply _ e.measurable hA, VectorMeasure.map_apply _ d.measurable hB]
  simp only [smul_eq_mul, ContinuousLinearMap.mul_apply']
  ring

/-- The image indices of the surviving output slots, in product order. -/
@[expose] def referenceUV_sourceProductImages {f₁ f₂ q₁ q₂ : ℕ}
    (a : (Fin f₁ ⊕ Fin (q₁+1)) → ℤ × ℤ) (b : (Fin f₂ ⊕ Fin (q₂+1)) → ℤ × ℤ) :
    (Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℤ × ℤ :=
  Sum.elim (Fin.addCases (a ∘ Sum.inl) (b ∘ Sum.inl))
    (Fin.addCases (fun i => a (Sum.inr (Fin.castAdd 1 i)))
      (fun i => b (Sum.inr (Fin.castAdd 1 i))))

theorem referenceUV_sourceProductImages_liftSign {f₁ f₂ q₁ q₂ : ℕ}
    (a : (Fin f₁ ⊕ Fin (q₁+1)) → ℤ × ℤ) (b : (Fin f₂ ⊕ Fin (q₂+1)) → ℤ × ℤ) :
    referenceUV_liftSign (referenceUV_sourceProductImages a b) =
      referenceUV_liftSign a * referenceUV_liftSign b := by
  simp [referenceUV_liftSign, Fin.prod_univ_add, referenceUV_sourceProductImages]

private theorem restoreSourceProduct_fixedImage {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ)
    (a : (Fin f₁ ⊕ Fin (q₁+1)) → ℤ × ℤ) (b : (Fin f₂ ⊕ Fin (q₂+1)) → ℤ × ℤ)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (p : ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ×
      ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) × (ℝ × ℝ)) :
    referenceUV_restoreSourceProduct j
      (referenceUV_fixedImageChart L a p.1, referenceUV_fixedImageChart L b p.2.1, p.2.2) =
    referenceUV_relativeImageChart L (referenceUV_sourceProductImages a b) j
      (referenceUV_restoreSourceProduct j p) := by
  let raw : (Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ :=
    Sum.elim (Fin.addCases (fun i => p.1 (Sum.inl i)) (fun i => p.2.1 (Sum.inl i) + p.2.2))
      (Fin.addCases (fun i => p.1 (Sum.inr (Fin.castAdd 1 i)))
        (fun i => p.2.1 (Sum.inr (Fin.castAdd 1 i)) + p.2.2))
  let d := referenceUV_imageDisplacement L ∘ referenceUV_sourceProductImages a b
  let raw' : (Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ := Sum.elim
      (Fin.addCases (fun i => referenceUV_fixedImageChart L a p.1 (Sum.inl i))
        (fun i => referenceUV_fixedImageChart L b p.2.1 (Sum.inl i) + p.2.2))
      (Fin.addCases (fun i => referenceUV_fixedImageChart L a p.1 (Sum.inr (Fin.castAdd 1 i)))
        (fun i => referenceUV_fixedImageChart L b p.2.1 (Sum.inr (Fin.castAdd 1 i)) + p.2.2))
  have hp : raw' = raw + d := by
    funext i
    rcases i with i | i
    · refine Fin.addCases (motive := fun i => raw' (Sum.inl i) = (raw + d) (Sum.inl i)) ?_ ?_ i
      · intro k
        simp [raw, raw', d, referenceUV_sourceProductImages, referenceUV_fixedImageChart, Pi.add_apply]
      · intro k
        simp [raw, raw', d, referenceUV_sourceProductImages, referenceUV_fixedImageChart, Pi.add_apply,
          add_right_comm]
    · refine Fin.addCases (motive := fun i => raw' (Sum.inr i) = (raw + d) (Sum.inr i)) ?_ ?_ i
      · intro k
        simp [raw, raw', d, referenceUV_sourceProductImages, referenceUV_fixedImageChart, Pi.add_apply]
      · intro k
        simp [raw, raw', d, referenceUV_sourceProductImages, referenceUV_fixedImageChart, Pi.add_apply,
          add_right_comm]
  change referenceUV_reanchor j raw' = referenceUV_reanchor j raw + referenceUV_reanchor j d
  rw [hp]
  funext i
  simp only [referenceUV_reanchor, Pi.add_apply]
  abel

/-- Signed change of image charts for the actual source product.
The displacement factor can be held in a common Haar cell. -/
theorem referenceUV_torusSourceProductOnChart_signedImages
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (μ : VectorMeasure ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (a : (Fin f₁ ⊕ Fin (q₁+1)) → ℤ × ℤ) (b : (Fin f₂ ⊕ Fin (q₂+1)) → ℤ × ℤ)
    (hv : Integrable (fun d => v (referenceUV_toSquareTorus L (-d)))
      (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2)))) :
    referenceUV_torusSourceProductOnChart L v j
      (referenceUV_liftSign a • μ.map (referenceUV_fixedImageChart L a))
      (referenceUV_liftSign b • ν.map (referenceUV_fixedImageChart L b)) =
    referenceUV_liftSign (referenceUV_sourceProductImages a b) •
      (referenceUV_torusSourceProductOnChart L v j μ ν).map
        (referenceUV_relativeImageChart L (referenceUV_sourceProductImages a b) j) := by
  let ρ := (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))).withDensityᵥ
    (fun d => v (referenceUV_toSquareTorus L (-d)))
  let B := ContinuousLinearMap.mul ℝ ℂ
  let ea := referenceUV_fixedImageChart L a
  let eb := referenceUV_fixedImageChart L b
  let e₀ := MeasurableEquiv.refl (ℝ × ℝ)
  let e := ea.prodCongr (eb.prodCongr e₀)
  let d := referenceUV_relativeImageChart L (referenceUV_sourceProductImages a b) j
  have : IsFiniteMeasure ρ.variation := by
    change IsFiniteMeasure
      (((volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))).withDensityᵥ
        (fun d => v (referenceUV_toSquareTorus L (-d)))).variation)
    rw [Measure.variation_withDensityᵥ hv]
    refine ⟨?_⟩
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hv.2
  have h₁ := prod_map_smul ν ρ eb e₀ (referenceUV_liftSign b) 1
  have h₂ := prod_map_smul μ (ν.prod ρ B) ea (eb.prodCongr e₀)
    (referenceUV_liftSign a) (referenceUV_liftSign b)
  have hρ : ρ.map e₀ = ρ := VectorMeasure.map_id ρ
  rw [hρ, mul_one, one_smul] at h₁
  change (((referenceUV_liftSign a • μ.map ea).prod
    ((referenceUV_liftSign b • ν.map eb).prod ρ B) B).map (referenceUV_restoreSourceProduct j)) =
    referenceUV_liftSign _ • (((μ.prod (ν.prod ρ B) B).map
      (referenceUV_restoreSourceProduct j)).map d)
  rw [h₁, h₂, VectorMeasure.map_smul, referenceUV_sourceProductImages_liftSign]
  congr 1
  apply VectorMeasure.ext
  intro A hA
  have hr := referenceUV_restoreSourceProduct_measurable j
  rw [VectorMeasure.map_apply _ hr hA, VectorMeasure.map_apply _ e.measurable (hr hA),
    VectorMeasure.map_apply _ d.measurable hA, VectorMeasure.map_apply _ hr (d.measurable hA)]
  congr 1
  ext p
  simp only [Set.mem_preimage]
  rw [show referenceUV_restoreSourceProduct j (e p) = d (referenceUV_restoreSourceProduct j p)
    from restoreSourceProduct_fixedImage L a b j p]

end TiltedIsing.Impl.RG
