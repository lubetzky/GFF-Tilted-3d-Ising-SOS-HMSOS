-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceAttachmentPairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarDisplacement
import Mathlib.Tactic

/-! # Gluing a smoothed scalar displacement in the weighted norm -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem appendedSource_weight_le (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) (hx : x (.inr 0) = 0)
    (z : ReferenceUVSquareTorus L) :
    referenceUV_torusSteinerWeight L κ (referenceUV_appendScalarSource L (x,z)) ≤
      referenceUV_torusSteinerWeight L κ x * referenceUV_torusScalarEdgeWeight L κ z := by
  classical
  let Q := referenceUV_toSquareTorus L
  let X := Finset.univ.image (fun i : Fin 2 ⊕ Fin 1 => Q (x i))
  let A := Finset.univ.image (fun i : Fin 2 ⊕ Fin 1 => Q (referenceUV_appendScalarSource L (x,z) i))
  let Y : Finset (ReferenceUVSquareTorus L) := {z}
  have h₀ : (0 : ReferenceUVSquareTorus L) ∈ X := by
    unfold X
    exact Finset.mem_image.mpr ⟨.inr 0,Finset.mem_univ _, by rw [hx]; rfl⟩
  have hsubset : A ⊆ X ∪ Y := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    rcases i with i | i
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨.inl i,Finset.mem_univ _,rfl⟩)
    · apply Finset.mem_union_right X
      change referenceUV_toSquareTorus L (referenceUV_squareCellLift L z) ∈ Y
      rw [referenceUV_squareCellLift_quotient]
      exact Finset.mem_singleton_self _
  have he : referenceUV_steinerWeight κ Y = 1 := by
    simp [Y, referenceUV_steinerWeight, referenceUV_steinerLength_singleton]
  have hglue := referenceUV_steinerWeight_union_le κ hκ X Y h₀ (Finset.mem_singleton_self z)
  have hdist : referenceUV_steinerEdgeWeight κ 0 z = referenceUV_edgeWeight κ ‖z‖ := by
    unfold referenceUV_steinerEdgeWeight referenceUV_edgeWeight
    rw [dist_comm, dist_zero_right]
  rw [he,mul_one,hdist] at hglue
  change ENNReal.ofReal (referenceUV_steinerWeight κ A) ≤
    ENNReal.ofReal (referenceUV_steinerWeight κ X) * ENNReal.ofReal (referenceUV_edgeWeight κ ‖z‖)
  rw [← ENNReal.ofReal_mul (by unfold referenceUV_steinerWeight; positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (referenceUV_steinerWeight_mono κ hκ ⟨0, Finset.mem_union_left Y h₀⟩ hsubset).trans hglue

/-- The attachment costs the weighted marked fermion mass times the
weighted scalar displacement mass, with the signed smoothing already
performed in the latter measure. -/
theorem referenceUV_torusAttachScalarSource_weightedVariation_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ) (j : Fin 2)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (Y : VectorMeasure (ReferenceUVSquareTorus L) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure Y.variation]
    (hμ : ∀ᵐ x ∂μ.variation, x (.inr 0) = 0) :
    let w := referenceUV_torusSteinerWeight (I := Fin 2 ⊕ Fin 1) L κ
    let e := referenceUV_torusScalarEdgeWeight L κ
    (∫⁻ z, w z ∂(referenceUV_torusAttachScalarSource L j μ Y).variation) ≤
      (∫⁻ x, w x ∂μ.variation) * ∫⁻ y, e y ∂Y.variation := by
  intro w e
  let X := (Fin 2 ⊕ Fin 1) → ℝ × ℝ
  let T := ReferenceUVSquareTorus L
  let P := μ.prod Y (ContinuousLinearMap.mul ℝ ℂ)
  let A := referenceUV_appendScalarSource (f := 2) L
  let U := P.map A
  let F := referenceUV_wrapReanchor L (Sum.inl j : Fin 2 ⊕ Fin 1)
  have hw : Measurable w := referenceUV_torusSteinerWeight_measurable L κ
  have he : Measurable e := referenceUV_torusScalarEdgeWeight_measurable L κ
  have hA : Measurable A := referenceUV_appendScalarSource_measurable L
  have hF : Measurable F := referenceUV_wrapReanchor_measurable L (Sum.inl j : Fin 2 ⊕ Fin 1)
  have hP : P.variation ≤ μ.variation.prod Y.variation := by
    simpa only [P, ContinuousLinearMap.opENorm_mul, one_smul] using
      (VectorMeasure.variation_prod_le (μ := μ) (ν := Y) (B := ContinuousLinearMap.mul ℝ ℂ))
  have hAE : ∀ᵐ p : X × T ∂(μ.variation.prod Y.variation), w (A p) ≤ w p.1 * e p.2 := by
    have h : ∀ᵐ p : X × T ∂(μ.variation.prod Y.variation), p.1 (.inr 0) = 0 := by
      have hpin : MeasurableSet {p : X × T | p.1 (.inr 0) = 0} :=
        (((measurable_pi_apply (Sum.inr 0 : Fin 2 ⊕ Fin 1)).comp
          (measurable_fst : Measurable (Prod.fst : X × T → X))) (measurableSet_singleton _))
      apply (Measure.ae_prod_iff_ae_ae hpin).mpr
      filter_upwards [hμ] with x hx
      exact Filter.Eventually.of_forall fun _ => hx
    filter_upwards [h] with z hz
    exact appendedSource_weight_le L κ hκ z.1 hz z.2
  change (∫⁻ z, w z ∂(referenceUV_wrappedCoefficientReanchor L (.inl j) U).variation) ≤ _
  calc
    _ ≤ ∫⁻ z, w z ∂U.variation.map F :=
      lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le L (.inl j) U) le_rfl
    _ = ∫⁻ z, w z ∂U.variation := by
      rw [lintegral_map hw hF]
      have hW (z : X) : w (F z) = w z :=
        referenceUV_torusSteinerWeight_wrap (I := Fin 2 ⊕ Fin 1) L κ (.inl j) z
      exact lintegral_congr hW
    _ ≤ ∫⁻ z, w z ∂P.variation.map A := lintegral_mono' VectorMeasure.variation_map_le le_rfl
    _ = ∫⁻ z, w (A z) ∂P.variation := lintegral_map hw hA
    _ ≤ ∫⁻ z, w (A z) ∂(μ.variation.prod Y.variation) := lintegral_mono' hP le_rfl
    _ ≤ ∫⁻ z, w z.1 * e z.2 ∂(μ.variation.prod Y.variation) := lintegral_mono_ae hAE
    _ = _ := lintegral_prod_mul hw.aemeasurable he.aemeasurable

end TiltedIsing.Impl.RG
