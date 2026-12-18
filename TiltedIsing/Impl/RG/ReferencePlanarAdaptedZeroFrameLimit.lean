-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSetwiseLimit
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedZeroEndpoint

/-! # Zero-coupling frame convergence

At zero coupling the frame series is exactly its order-one coefficient, so
its weighted geometric cutoff estimate gives the required setwise limit.
-/

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The zero-coupling frame series inherits a weighted geometric coefficient
limit. This includes all measurable collision sets. -/
theorem referencePlanar_zeroFrameLimit_of_weighted_geometric
    {X : Type*} [MeasurableSpace X]
    (μ : ℕ → ℕ → VectorMeasure X ℂ) (ν : VectorMeasure X ℂ)
    (hu : ∀ N, (∑' n, ((0 : ℂ)^n • μ N n).variation univ) ≠ ⊤)
    (w : X → ℝ≥0∞) (hw : ∀ x, 1 ≤ w x)
    (A θ : ℝ≥0∞) (hA : A ≠ ⊤) (hθ : θ < 1)
    (hlim : ∀ N, (∫⁻ x, w x ∂(ν - μ N 0).variation) ≤ A * θ^N) :
    ∀ S, MeasurableSet S → Tendsto
      (fun N => referenceUV_sumCoefficients (fun n => (0 : ℂ)^n • μ N n) (hu N) S)
      atTop (nhds (ν S)) := by
  have hv := referencePlanar_scaledVariation_tendsto_of_weighted_geometric
    (fun N => μ N 0) ν w hw A θ hA hθ (1 : ℂ) hlim
  simp only [one_smul] at hv
  intro S hS
  have H := referencePlanar_setwise_tendsto_of_variation _ _ hv S
  convert H using 1
  ext N
  exact congrArg (fun m : VectorMeasure X ℂ => m S)
    (referencePlanar_zeroFrameSum_eq_first (μ N) (hu N))

/-- The zero-coupling limit for the actual width-frame coefficient series,
from its order-one weighted cutoff estimate. -/
theorem referencePlanar_widthZeroFrameLimit_of_weighted_geometric
    (width κ : ℝ) (hκ : 0 ≤ κ) (f : ℕ) (hf : 2 ≤ f ∧ Even f)
    (α : Fin f → Bool × Bool)
    (ν : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hu : ∀ N, (∑' n, ((0 : ℂ)^n •
      referencePlanar_widthCoefficient (r := n+1) width Fin.elim0 α 0 N
        (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤)
    (A θ : ℝ≥0∞) (hA : A ≠ ⊤) (hθ : θ < 1)
    (hlim : ∀ N, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν -
      referencePlanar_widthCoefficient (r := 1) width Fin.elim0 α 0 N
        (Sum.inl ⟨0, by omega⟩)).variation) ≤ A * θ^N) :
    ∀ S, MeasurableSet S → Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => (0 : ℂ)^n • referencePlanar_widthCoefficient (r := n+1)
          width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) (hu N) S)
      atTop (nhds (ν S)) := by
  letI : Nonempty (Fin f ⊕ Fin 0) := ⟨Sum.inl ⟨0, by omega⟩⟩
  exact referencePlanar_zeroFrameLimit_of_weighted_geometric
    (fun N n => referencePlanar_widthCoefficient (r := n+1) width Fin.elim0 α 0 N
      (Sum.inl ⟨0, by omega⟩)) ν hu (referencePlanar_steinerWeight κ)
    (referencePlanar_steinerWeight_one_le κ hκ) A θ hA hθ hlim

end TiltedIsing.Impl.RG
