-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointUniform
public import TiltedIsing.Impl.RG.ReferenceUVTorusEndpointSupport
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import Mathlib.Tactic

/-! # Root support of planar coefficients and their limits -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- A finite sum of vector measures preserves a common almost-everywhere property. -/
theorem referencePlanar_finsetSum_ae {X A : Type*} [MeasurableSpace X]
    (s : Finset A) (ν : A → VectorMeasure X ℂ) (p : X → Prop)
    (h : ∀ a ∈ s, ∀ᵐ x ∂(ν a).variation, p x) :
    ∀ᵐ x ∂(∑ a ∈ s, ν a).variation, p x := by
  apply ae_mono (VectorMeasure.variation_finsetSum_le s ν)
  exact ae_finsetSum_measure_iff.mpr h

/-- Every selected planar measure is carried by its output root. -/
theorem referencePlanar_bareSelectedLog_anchor_ae {r q f : ℕ}
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (h : ℤ) (n : ℕ) :
    ∀ᵐ x ∂(referencePlanar_bareSelectedLog χ s j h n).variation, x j = 0 := by
  unfold referencePlanar_bareSelectedLog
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
theorem referencePlanar_coefficient_anchor_ae {r q f : ℕ}
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) :
    ∀ᵐ x ∂(referencePlanar_coefficient (r := r) χ α h n j).variation, x j = 0 := by
  classical
  have hord (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
      ∀ᵐ x ∂(referencePlanar_orderedCoefficient (r := r) χ α h n j).variation, x j = 0 := by
    unfold referencePlanar_orderedCoefficient
    rw [VectorMeasure.variation_smul]
    apply Measure.ae_smul_measure _ _
    exact referencePlanar_finsetSum_ae _ _ _ (fun s _ => referencePlanar_bareSelectedLog_anchor_ae χ s j h n)
  unfold referencePlanar_coefficient referenceUV_symmetrizeCoefficient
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
theorem referencePlanar_endpointLimit_anchor_ae {r q f : ℕ}
    (κ : ℝ) (hκ : 0 ≤ κ) (A θ : ℝ≥0∞) (hA : A ≠ ⊤) (hθ : θ < 1)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hΔ : ∀ N : ℕ, (∫⁻ x, referencePlanar_steinerWeight κ x ∂
      (μ - referencePlanar_coefficient (r := r) χ α 0 N j).variation) ≤ A * θ^N) :
    ∀ᵐ x ∂μ.variation, x j = 0 := by
  letI : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  exact referenceUV_ae_of_weightedVariationCutoff μ _ _
    (referencePlanar_steinerWeight_one_le κ hκ) A θ hA hθ hΔ _
    (fun N => referencePlanar_coefficient_anchor_ae χ α 0 N j)

/-- The evaluated planar coupling series remains pinned at the first field slot. -/
theorem referencePlanar_endpointSeries_anchor_ae {f : ℕ} (hf : 2 ≤ f)
    (κ : ℝ) (hκ : 0 ≤ κ) (A : ℕ → ℝ≥0∞) (θ : ℝ≥0∞)
    (hA : ∀ r, A r ≠ ⊤) (hθ : θ < 1)
    (α : Fin f → Bool × Bool) (g : ℂ)
    (μ : ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hs : (∑' r, (g^(r+1) • μ r).variation Set.univ) ≠ ⊤)
    (hΔ : ∀ r N : ℕ, (∫⁻ x, referencePlanar_steinerWeight κ x ∂
      (μ r - referencePlanar_coefficient (r := r+1) (Fin.elim0 : Fin 0 → Bool) α 0 N
        (Sum.inl ⟨0, by omega⟩)).variation) ≤ A r * θ^N) :
    ∀ᵐ x ∂(referenceUV_sumCoefficients (fun r => g^(r+1) • μ r) hs).variation,
      x (Sum.inl ⟨0, by omega⟩) = 0 := by
  apply referenceTorus_sumCoefficients_ae μ (fun r => g^(r+1)) hs
  intro r
  exact referencePlanar_endpointLimit_anchor_ae κ hκ (A r) θ (hA r) hθ _ α _ (μ r) (hΔ r)

/-- A coupling series with finite total variation has finite variation itself. -/
theorem referencePlanar_endpointSeries_finite {X : Type*} [MeasurableSpace X]
    (μ : ℕ → VectorMeasure X ℂ)
    (hs : (∑' r, (μ r).variation Set.univ) ≠ ⊤) :
    IsFiniteMeasure (referenceUV_sumCoefficients μ hs).variation := by
  haveI : IsFiniteMeasure (Measure.sum fun r => (μ r).variation) := by
    constructor
    simpa [Measure.sum_apply] using (lt_top_iff_ne_top.mpr hs)
  exact isFiniteMeasure_of_le _ (referenceUV_sumCoefficients_variation_le μ hs)

/-- Label conversion and removal of the empty source block preserve
finite variation and root support. -/
theorem referencePlanar_labelConversion_support
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hfin : ∀ f α, IsFiniteMeasure (ν f α).variation)
    (hpin : ∀ (n : ℕ) α, Even (n+2) → ∀ᵐ x ∂(ν (n+2) α).variation,
      x (Sum.inl 0) = 0) (n : ℕ) (α : Fin (n+2) → Fin 4) :
    IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure ν n α).variation ∧
      (∀ᵐ z ∂(referenceTorus_uvLimitMarkMeasure ν n α).variation, z 0 = 0) := by
  classical
  constructor
  · unfold referenceTorus_uvLimitMarkMeasure
    split_ifs
    · have := hfin (n+2) (referenceTorus_jetToLabel ∘ α)
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    · rw [VectorMeasure.variation_zero]
      infer_instance
  · unfold referenceTorus_uvLimitMarkMeasure
    split_ifs with he
    · have h1 : ∀ᵐ z ∂((ν (n+2) (referenceTorus_jetToLabel ∘ α)).variation.map
          (referenceTorus_dropSources (n+2))), z 0 = 0 := by
        rw [ae_map_iff (referenceTorus_dropSources_measurable _).aemeasurable
          (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
        exact hpin n _ he
      exact ae_mono VectorMeasure.variation_map_le h1
    · rw [VectorMeasure.variation_zero]
      exact ae_zero.symm ▸ Filter.eventually_bot

/-- Dropping the empty source block leaves the planar Steiner weight unchanged. -/
theorem referencePlanar_steinerWeight_dropSources (κ : ℝ) (f : ℕ)
    (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) :
    referencePlanar_steinerWeight κ (referenceTorus_dropSources f x) =
      referencePlanar_steinerWeight κ x := by
  classical
  unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
  congr 2
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, referenceTorus_dropSources]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  · rintro ⟨j, rfl⟩
    rcases j with i | e
    · exact ⟨i, rfl⟩
    · exact e.elim0

/-- Conversion does not increase the planar Steiner weighted variation. -/
theorem referencePlanar_labelConversion_weight_le
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (κ : ℝ) (n : ℕ) (α : Fin (n+2) → Fin 4) :
    (∫⁻ x, referencePlanar_steinerWeight κ x ∂
      (referenceTorus_uvLimitMarkMeasure ν n α).variation) ≤
    ∫⁻ x, referencePlanar_steinerWeight κ x ∂
      (ν (n+2) (referenceTorus_jetToLabel ∘ α)).variation := by
  classical
  unfold referenceTorus_uvLimitMarkMeasure
  split_ifs
  · calc
      _ ≤ ∫⁻ x, referencePlanar_steinerWeight κ x ∂
          ((ν (n+2) (referenceTorus_jetToLabel ∘ α)).variation.map
            (referenceTorus_dropSources (n+2))) :=
          lintegral_mono' VectorMeasure.variation_map_le le_rfl
      _ = _ := by
        rw [lintegral_map (referencePlanar_steinerWeight_measurable κ)
          (referenceTorus_dropSources_measurable _)]
        simp only [referencePlanar_steinerWeight_dropSources]
  · rw [VectorMeasure.variation_zero, lintegral_zero_measure]
    exact bot_le

end TiltedIsing.Impl.RG
