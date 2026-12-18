-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContinuumBBF
import Mathlib.Tactic

/-! # Opposite-source trace on continuum coefficient measures

The source-contraction bound. The two deleted source slots enter only through their
relative displacement. A remaining fermion or source position supplies
the anchor, including when the two deleted positions coincide.
-/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The anchored trace that removes two opposite source derivatives.
The map `drop` keeps the anchored surviving slots. The number of
choices of differentiated slots multiplies the potential in the trace. -/
@[expose] noncomputable def referenceUV_traceSourcePair
    {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G]
    (μ : VectorMeasure X ℂ) (V : G → ℂ) (displacement : X → G)
    (drop : X → Y) (qplus qminus : ℕ) : VectorMeasure Y ℂ :=
  (μ.withDensity (fun x => ((qplus + 1 : ℕ) : ℂ) * ((qminus + 1 : ℕ) : ℂ) *
    V (displacement x)) (ContinuousLinearMap.mul ℝ ℂ)).map drop

/-- The source-pair trace costs the sup norm of the potential and the
multiplicity of source derivatives. Monotonicity of the weight under
`drop` is the only spatial weight hypothesis in this estimate. -/
theorem referenceUV_traceSourcePair_weightedVariation
    {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (V : G → ℂ) (hV : Measurable V) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z, ‖V z‖ ≤ C)
    (displacement : X → G) (hd : Measurable displacement)
    (drop : X → Y) (hdrop : Measurable drop) (qplus qminus : ℕ)
    (w : Y → ℝ≥0∞) (W : X → ℝ≥0∞) (hw : Measurable w) (hW : Measurable W)
    (hmono : ∀ x, w (drop x) ≤ W x) :
    (∫⁻ y, w y ∂(referenceUV_traceSourcePair μ V displacement drop qplus qminus).variation) ≤
      ENNReal.ofReal ((qplus + 1 : ℝ) * (qminus + 1 : ℝ) * C) *
        ∫⁻ x, W x ∂μ.variation := by
  let F := fun x => ((qplus + 1 : ℕ) : ℂ) * ((qminus + 1 : ℕ) : ℂ) * V (displacement x)
  have hF : Measurable F := measurable_const.mul (hV.comp hd)
  have hsup (x : X) : ‖F x‖ ≤ (qplus + 1 : ℝ)*(qminus + 1 : ℝ)*C := by
    simp only [F, norm_mul, Complex.norm_natCast]
    push_cast
    exact mul_le_mul_of_nonneg_left (hbound _) (by positivity)
  have hFin : μ.Integrable F :=
    Integrable.of_bound hF.stronglyMeasurable.aestronglyMeasurable _ (Filter.Eventually.of_forall hsup)
  apply referenceUV_projectWeightedVariation_of_bound μ F hFin drop hdrop w W hw hW hmono
  intro x
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hsup x)

end TiltedIsing.Impl.RG
