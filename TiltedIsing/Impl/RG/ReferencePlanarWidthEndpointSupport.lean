-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointUniform
public import TiltedIsing.Impl.RG.ReferencePlanarEndpointSupport

import Mathlib.Tactic

/-! # Root support of width-dependent endpoint coefficients -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Every selected planar measure is carried by its output root. -/
theorem referencePlanar_widthSelectedLog_anchor_ae {r q f : ℕ}
    (width : ℝ) (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (h : ℤ) (n : ℕ) :
    ∀ᵐ x ∂(referencePlanar_widthSelectedLog width χ s j h n).variation, x j = 0 := by
  unfold referencePlanar_widthSelectedLog
  apply ae_mono VectorMeasure.variation_map_le
  have hm : Measurable (referenceUV_reanchor j ∘ fun x : ReferenceUVBarePositions r q =>
      fun i => x (referenceUV_bareOutputSite s i)) :=
    (referenceUV_reanchor_measurable j).comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hz : MeasurableSet {x : (Fin f ⊕ Fin q) → ℝ × ℝ | x j = 0} :=
    (measurable_pi_apply j) (measurableSet_singleton 0)
  apply (ae_map_iff hm.aemeasurable hz).mpr
  filter_upwards [] with x
  simp [referenceUV_reanchor]

/-- Projection over the fermion and source permutations retains the pinned root. -/
theorem referencePlanar_widthCoefficient_anchor_ae {r q f : ℕ}
    (width : ℝ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) :
    ∀ᵐ x ∂(referencePlanar_widthCoefficient (r := r) width χ α h n j).variation, x j = 0 := by
  classical
  have hord (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
      ∀ᵐ x ∂(referencePlanar_widthOrderedCoefficient (r := r) width χ α h n j).variation, x j = 0 := by
    unfold referencePlanar_widthOrderedCoefficient
    rw [VectorMeasure.variation_smul]
    apply Measure.ae_smul_measure _ _
    exact referencePlanar_finsetSum_ae _ _ _ (fun s _ => referencePlanar_widthSelectedLog_anchor_ae width χ s j h n)
  unfold referencePlanar_widthCoefficient referenceUV_symmetrizeCoefficient
  rw [VectorMeasure.variation_smul]
  apply Measure.ae_smul_measure _ _
  apply referencePlanar_finsetSum_ae
  intro p _
  apply referencePlanar_finsetSum_ae
  intro t _
  rw [VectorMeasure.variation_smul]
  apply Measure.ae_smul_measure _ _
  apply ae_mono VectorMeasure.variation_map_le
  have hm : Measurable (fun x : (Fin f ⊕ Fin q) → ℝ × ℝ => x ∘ p.sumCongr t) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hz : MeasurableSet {x : (Fin f ⊕ Fin q) → ℝ × ℝ | x j = 0} :=
    (measurable_pi_apply j) (measurableSet_singleton 0)
  apply (ae_map_iff hm.aemeasurable hz).mpr
  exact hord _ _ _

/-- Weighted variation limits preserve the planar pinned root. -/
theorem referencePlanar_widthEndpointLimit_anchor_ae {r q f : ℕ}
    (width : ℝ) (κ : ℝ) (hκ : 0 ≤ κ) (A θ : ℝ≥0∞) (hA : A ≠ ⊤) (hθ : θ < 1)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hΔ : ∀ N : ℕ, (∫⁻ x, referencePlanar_steinerWeight κ x ∂
      (μ - referencePlanar_widthCoefficient (r := r) width χ α 0 N j).variation) ≤ A * θ^N) :
    ∀ᵐ x ∂μ.variation, x j = 0 := by
  letI : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  exact referenceUV_ae_of_weightedVariationCutoff μ _ _
    (referencePlanar_steinerWeight_one_le κ hκ) A θ hA hθ hΔ _
    (fun N => referencePlanar_widthCoefficient_anchor_ae width χ α 0 N j)

/-- The evaluated planar coupling series remains pinned at the first field slot. -/
theorem referencePlanar_widthEndpointSeries_anchor_ae {f : ℕ} (hf : 2 ≤ f)
    (width : ℝ) (κ : ℝ) (hκ : 0 ≤ κ) (A : ℕ → ℝ≥0∞) (θ : ℝ≥0∞)
    (hA : ∀ r, A r ≠ ⊤) (hθ : θ < 1)
    (α : Fin f → Bool × Bool) (g : ℂ)
    (μ : ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hs : (∑' r, (g^(r+1) • μ r).variation Set.univ) ≠ ⊤)
    (hΔ : ∀ r N : ℕ, (∫⁻ x, referencePlanar_steinerWeight κ x ∂
      (μ r - referencePlanar_widthCoefficient (r := r+1) width (Fin.elim0 : Fin 0 → Bool) α 0 N
        (Sum.inl ⟨0, by omega⟩)).variation) ≤ A r * θ^N) :
    ∀ᵐ x ∂(referenceUV_sumCoefficients (fun r => g^(r+1) • μ r) hs).variation,
      x (Sum.inl ⟨0, by omega⟩) = 0 := by
  apply referenceTorus_sumCoefficients_ae μ (fun r => g^(r+1)) hs
  intro r
  exact referencePlanar_widthEndpointLimit_anchor_ae width κ hκ (A r) θ (hA r) hθ _ α _ (μ r) (hΔ r)

end TiltedIsing.Impl.RG
