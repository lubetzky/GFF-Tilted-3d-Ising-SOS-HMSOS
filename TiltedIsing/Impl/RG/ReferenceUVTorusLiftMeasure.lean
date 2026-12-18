-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
public import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
import Mathlib.Tactic

/-! # Signed change of chart for reference coefficient measures

A lifted coefficient is represented by a vector measure in a
chosen chart. The change of chart multiplies by the product of the
fermion image signs before transporting the measure. The source slots
have no sign. The chart maps may change the pinned position.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The displacement of an image of the square torus. -/
@[expose] def referenceUV_imageDisplacement (L : ℝ) (a : ℤ × ℤ) : ℝ × ℝ :=
  (L * (a.1 : ℝ), L * (a.2 : ℝ))

/-- The character of a change of lifts of the output slots. -/
@[expose] noncomputable def referenceUV_liftSign {f q : ℕ}
    (a : Fin f ⊕ Fin q → ℤ × ℤ) : ℂ :=
  ∏ i : Fin f, referenceDensityTorusImageSign (a (Sum.inl i))

theorem referenceUV_imageSign_sq (a : ℤ × ℤ) :
    referenceDensityTorusImageSign a ^ 2 = 1 := by
  unfold referenceDensityTorusImageSign
  split_ifs <;> norm_num

theorem referenceUV_liftSign_enorm {f q : ℕ} (a : Fin f ⊕ Fin q → ℤ × ℤ) :
    ‖referenceUV_liftSign a‖ₑ = 1 := by
  have h : ‖referenceUV_liftSign a‖₊ = 1 := by
    rw [referenceUV_liftSign, nnnorm_prod]
    apply Finset.prod_eq_one
    intro i _
    unfold referenceDensityTorusImageSign
    split_ifs <;> simp
  simpa [enorm_eq_nnnorm] using congrArg ((↑) : NNReal → ℝ≥0∞) h

/-- Expressed on two charts with the same slot labels. The equation
on positions allows simultaneous translation before changing lifts,
so the maps may use different pinned coordinates. -/
@[expose] noncomputable def ReferenceUVSignedReanchor {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {f q : ℕ}
    (L : ℝ) (x : X → (Fin f ⊕ Fin q) → ℝ × ℝ) (y : Y → (Fin f ⊕ Fin q) → ℝ × ℝ)
    (e : X ≃ᵐ Y) (a : X → (Fin f ⊕ Fin q) → ℤ × ℤ) (t : X → ℝ × ℝ)
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ) : Prop :=
  (∀ z i, y (e z) i = x z i + t z + referenceUV_imageDisplacement L (a z i)) ∧
    ν = (μ.withDensity (fun z => referenceUV_liftSign (a z))
      (ContinuousLinearMap.mul ℝ ℂ)).map e

/-- Multiplying by a measurable pointwise image sign preserves the
variation measure, including any mass on collision diagonals. -/
theorem referenceUV_variation_withLiftSign {X : Type*} [MeasurableSpace X]
    {f q : ℕ} (a : X → (Fin f ⊕ Fin q) → ℤ × ℤ) (μ : VectorMeasure X ℂ)
    [IsFiniteMeasure μ.variation] (ha : Measurable fun z => referenceUV_liftSign (a z)) :
    (μ.withDensity (fun z => referenceUV_liftSign (a z))
      (ContinuousLinearMap.mul ℝ ℂ)).variation = μ.variation := by
  have hbound (z : X) : ‖referenceUV_liftSign (a z)‖ ≤ 1 := by
    have hz := referenceUV_liftSign_enorm (a z)
    exact le_of_eq (by simpa using congrArg ENNReal.toReal hz)
  have hi : μ.Integrable (fun z => referenceUV_liftSign (a z)) :=
    Integrable.of_bound ha.stronglyMeasurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hbound)
  rw [VectorMeasure.variation_withDensity hi (by intro u v; simp [nnnorm_mul]),
    VectorMeasure.variation_transpose_eq _ _ (by intro u v; simp [nnnorm_mul])]
  simp_rw [referenceUV_liftSign_enorm]
  simp

/-- Variation transforms by the unsigned pushforward on any two 
charts. -/
theorem ReferenceUVSignedReanchor.variation {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {f q : ℕ}
    {L : ℝ} {x : X → (Fin f ⊕ Fin q) → ℝ × ℝ} {y : Y → (Fin f ⊕ Fin q) → ℝ × ℝ}
    {e : X ≃ᵐ Y} {a : X → (Fin f ⊕ Fin q) → ℤ × ℤ} {t : X → ℝ × ℝ}
    {μ : VectorMeasure X ℂ} {ν : VectorMeasure Y ℂ} [IsFiniteMeasure μ.variation]
    (h : ReferenceUVSignedReanchor L x y e a t μ ν)
    (ha : Measurable fun z => referenceUV_liftSign (a z)) :
    ν.variation = μ.variation.map e := by
  rw [h.2, e.measurableEmbedding.variation_map, referenceUV_variation_withLiftSign a μ ha]

/-- Any measurable weight of the relative torus coordinates gives the
same weighted variation in both charts. -/
theorem ReferenceUVSignedReanchor.weightedVariation {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {f q : ℕ}
    {L : ℝ} {x : X → (Fin f ⊕ Fin q) → ℝ × ℝ} {y : Y → (Fin f ⊕ Fin q) → ℝ × ℝ}
    {e : X ≃ᵐ Y} {a : X → (Fin f ⊕ Fin q) → ℤ × ℤ} {t : X → ℝ × ℝ}
    {μ : VectorMeasure X ℂ} {ν : VectorMeasure Y ℂ} [IsFiniteMeasure μ.variation]
    (h : ReferenceUVSignedReanchor L x y e a t μ ν)
    (ha : Measurable fun z => referenceUV_liftSign (a z))
    (w : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℝ≥0∞)
    (hw : Measurable (w ∘ y))
    (hwtrans : ∀ z d (b : Fin f ⊕ Fin q → ℤ × ℤ), w (fun i => z i + d + referenceUV_imageDisplacement L (b i)) = w z) :
    (∫⁻ z, w (y z) ∂ν.variation) = ∫⁻ z, w (x z) ∂μ.variation := by
  rw [h.variation ha, lintegral_map (show Measurable (fun z => w (y z)) from hw) e.measurable]
  apply lintegral_congr
  intro z
  have hy : y (e z) = fun i => x z i + t z + referenceUV_imageDisplacement L (a z i) :=
    funext (h.1 z)
  rw [hy, hwtrans]

/-- A contracted leg has two image signs, one from its coefficient
and one from its covariance. Their product is one. -/
theorem referenceUV_contractedLiftSign_cancel (a : ℤ × ℤ) (z : ℂ) :
    referenceDensityTorusImageSign a * (referenceDensityTorusImageSign a * z) = z := by
  rw [← mul_assoc, ← pow_two, referenceUV_imageSign_sq, one_mul]

end TiltedIsing.Impl.RG
