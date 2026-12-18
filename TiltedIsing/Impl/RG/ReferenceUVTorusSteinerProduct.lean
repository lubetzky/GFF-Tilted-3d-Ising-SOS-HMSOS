-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientProductRestore
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import TiltedIsing.Impl.RG.ReferenceUVJoinedVariationOnSupport
import Mathlib.Tactic

/-! # Weighted spatial bounds for the centered source product -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The weight spent by an interaction joining two marked sources.
The torus metric takes the length of the relative displacement. -/
@[expose] noncomputable def referenceUV_torusProductEdgeWeight (L : ℝ) [Fact (0 < L)]
    (κ : ℝ) (d : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (0 : ReferenceUVSquareTorus L)
    (referenceUV_toSquareTorus L d))

private theorem centeredSourceProduct_weight_le
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (x : (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) (y : (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ)
    (hx : x (.inr (Fin.last q₁)) = 0) (hy : y (.inr (Fin.last q₂)) = 0) (d : ℝ × ℝ) :
    referenceUV_torusSteinerWeight L κ (referenceUV_restoreSourceProduct j (x,y,d)) ≤
      referenceUV_torusSteinerWeight L κ x *
        (referenceUV_torusSteinerWeight L κ y * referenceUV_torusProductEdgeWeight L κ d) := by
  classical
  let G := ReferenceUVSquareTorus L
  let t := referenceUV_toSquareTorus L d
  let X := Finset.univ.image (referenceUV_toSquareTorus L ∘ x)
  let Y := Finset.univ.image (referenceUV_toSquareTorus L ∘ y)
  let y' := fun i => y i + d
  let Z := Finset.univ.image (referenceUV_toSquareTorus L ∘ y')
  let S := Finset.univ.image (referenceUV_toSquareTorus L ∘ referenceUV_mergeSourceProduct x y')
  have hx₀ : (0 : G) ∈ X := by
    apply Finset.mem_image.mpr
    refine ⟨Sum.inr (Fin.last q₁), Finset.mem_univ _, ?_⟩
    change referenceUV_toSquareTorus L (x (.inr (Fin.last q₁))) = 0
    rw [hx]
    rfl
  have hy₀ : t ∈ Z := by
    apply Finset.mem_image.mpr
    refine ⟨Sum.inr (Fin.last q₂), Finset.mem_univ _, ?_⟩
    dsimp [y']
    rw [hy, zero_add]
  have hs : S ⊆ X ∪ Z := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    rcases i with i | i
    · refine Fin.addCases (motive := fun i => (referenceUV_toSquareTorus L ∘
        referenceUV_mergeSourceProduct x y') (.inl i) ∈ X ∪ Z) ?_ ?_ i
      · intro k
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨.inl k, Finset.mem_univ _, by simp [referenceUV_mergeSourceProduct]⟩
      · intro k
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨.inl k, Finset.mem_univ _, by simp [referenceUV_mergeSourceProduct]⟩
    · refine Fin.addCases (motive := fun i => (referenceUV_toSquareTorus L ∘
        referenceUV_mergeSourceProduct x y') (.inr i) ∈ X ∪ Z) ?_ ?_ i
      · intro k
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨.inr (Fin.castAdd 1 k), Finset.mem_univ _,
          by simp [referenceUV_mergeSourceProduct]⟩
      · intro k
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨.inr (Fin.castAdd 1 k), Finset.mem_univ _,
          by simp [referenceUV_mergeSourceProduct]⟩
  let e : G ≃ G := ⟨(· + t), (· - t), fun z => add_sub_cancel_right z t, fun z => sub_add_cancel z t⟩
  have he : Isometry e := Isometry.of_dist_eq fun a b => dist_add_right a b t
  have hZ : Z = Y.map e.toEmbedding := by
    ext a
    simp only [Z, Y, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map, Function.comp_apply]
    have ht (i : Fin f₂ ⊕ Fin (q₂+1)) : referenceUV_toSquareTorus L (y' i) =
        e (referenceUV_toSquareTorus L (y i)) :=
      Prod.ext (AddCircle.coe_add L (y i).1 d.1) (AddCircle.coe_add L (y i).2 d.2)
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, ⟨i,rfl⟩, (ht i).symm.trans hi⟩
    · rintro ⟨b, ⟨i,rfl⟩, hi⟩
      exact ⟨i, (ht i).trans hi⟩
  have hZ' : referenceUV_steinerWeight κ Z = referenceUV_steinerWeight κ Y := by
    rw [hZ, referenceUV_steinerWeight_map e he κ Y]
  have hj := (referenceUV_centerSourceProduct_wrap L j x y d).1
  rw [← referenceUV_torusSteinerWeight_wrap L κ j (referenceUV_restoreSourceProduct j (x,y,d)),
    hj, referenceUV_torusSteinerWeight_wrap]
  change ENNReal.ofReal (referenceUV_steinerWeight κ S) ≤
    ENNReal.ofReal (referenceUV_steinerWeight κ X) *
      (ENNReal.ofReal (referenceUV_steinerWeight κ Y) *
        ENNReal.ofReal (referenceUV_steinerEdgeWeight κ 0 t))
  have hX : 0 ≤ referenceUV_steinerWeight κ X := by unfold referenceUV_steinerWeight; positivity
  have hY : 0 ≤ referenceUV_steinerWeight κ Y := by unfold referenceUV_steinerWeight; positivity
  have h := (referenceUV_steinerWeight_mono κ hκ ⟨0,Finset.mem_union_left _ hx₀⟩ hs).trans
    (referenceUV_steinerWeight_union_le κ hκ X Z hx₀ hy₀)
  rw [hZ', mul_assoc] at h
  rw [← ENNReal.ofReal_mul hY, ← ENNReal.ofReal_mul hX]
  exact ENNReal.ofReal_le_ofReal h

set_option backward.isDefEq.respectTransparency false in
/-- The centered opposite-source product pays one weighted potential
mass and the two pinned weighted coefficient masses. -/
theorem referenceUV_torusSourceProduct_steinerVariation_le
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (μ : VectorMeasure ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hm : ∀ᵐ x ∂μ.variation, x (.inr (Fin.last q₁)) = 0)
    (hn : ∀ᵐ y ∂ν.variation, y (.inr (Fin.last q₂)) = 0) :
    (∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂(referenceUV_torusSourceProductPinned L v j μ ν).variation) ≤
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ.variation) *
      (∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂ν.variation) *
      ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
        ∂(volume.restrict (Metric.closedBall 0 (L/2))) := by
  classical
  let X := (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ
  let Y := (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let C := fun d => v (referenceUV_toSquareTorus L (-d))
  let ρ := m.withDensityᵥ C
  let F := referenceUV_restoreSourceProduct j
  let w := referenceUV_torusSteinerWeight (I := Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) L κ
  let wx := referenceUV_torusSteinerWeight (I := Fin f₁ ⊕ Fin (q₁+1)) L κ
  let wy := referenceUV_torusSteinerWeight (I := Fin f₂ ⊕ Fin (q₂+1)) L κ
  let wd := referenceUV_torusProductEdgeWeight L κ
  haveI : Nonempty (Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) := ⟨j⟩
  haveI : Nonempty (Fin f₁ ⊕ Fin (q₁+1)) := ⟨.inr (Fin.last q₁)⟩
  haveI : Nonempty (Fin f₂ ⊕ Fin (q₂+1)) := ⟨.inr (Fin.last q₂)⟩
  haveI : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hCm : Measurable C := hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp measurable_neg)
  have hC : Integrable C m := Integrable.of_bound hCm.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun _ => hK _ (Set.mem_univ _))
  haveI : IsFiniteMeasure ρ.variation := by
    unfold ρ
    rw [Measure.variation_withDensityᵥ hC]
    refine ⟨?_⟩
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hC.2
  have hwd : Measurable wd := by
    have hc : Continuous (referenceUV_steinerEdgeWeight κ (0 : ReferenceUVSquareTorus L)) := by
      unfold referenceUV_steinerEdgeWeight
      fun_prop
    exact hc.measurable.ennreal_ofReal.comp (referenceUV_toSquareTorus_measurable L)
  have hw : Measurable w := referenceUV_torusSteinerWeight_measurable L κ
  have hF : Measurable F := referenceUV_restoreSourceProduct_measurable j
  have hweight : ∀ᵐ p : X × Y × (ℝ × ℝ) ∂(μ.variation.prod (ν.variation.prod ρ.variation)),
      w (F p) ≤ wx p.1 * (wy p.2.1 * wd p.2.2) := by
    have hm₀ : MeasurableSet {p : X × Y × (ℝ × ℝ) | p.1 (.inr (Fin.last q₁)) = 0} :=
      ((measurable_pi_apply _).comp measurable_fst) (measurableSet_singleton _)
    have hn₀ : MeasurableSet {p : Y × (ℝ × ℝ) | p.1 (.inr (Fin.last q₂)) = 0} :=
      ((measurable_pi_apply _).comp measurable_fst) (measurableSet_singleton _)
    have hm' : ∀ᵐ p : X × Y × (ℝ × ℝ) ∂(μ.variation.prod (ν.variation.prod ρ.variation)),
        p.1 (.inr (Fin.last q₁)) = 0 := by
      rw [Measure.ae_prod_iff_ae_ae hm₀]
      filter_upwards [hm] with x hx
      exact Filter.Eventually.of_forall fun _ => hx
    have hn' : ∀ᵐ p : Y × (ℝ × ℝ) ∂(ν.variation.prod ρ.variation),
        p.1 (.inr (Fin.last q₂)) = 0 := by
      rw [Measure.ae_prod_iff_ae_ae hn₀]
      filter_upwards [hn] with y hy
      exact Filter.Eventually.of_forall fun _ => hy
    have hn'' : ∀ᵐ p : X × Y × (ℝ × ℝ) ∂(μ.variation.prod (ν.variation.prod ρ.variation)),
        p.2.1 (.inr (Fin.last q₂)) = 0 := by
      have H : MeasurableSet {p : X × Y × (ℝ × ℝ) | p.2.1 (.inr (Fin.last q₂)) = 0} :=
        (measurable_snd : Measurable (Prod.snd : X × (Y × (ℝ × ℝ)) → Y × (ℝ × ℝ))) hn₀
      rw [Measure.ae_prod_iff_ae_ae H]
      exact Filter.Eventually.of_forall fun _ => hn'
    filter_upwards [hm',hn''] with p hp hq
    exact centeredSourceProduct_weight_le L κ hκ j p.1 p.2.1 hp hq p.2.2
  let τ := referenceUV_torusSourceProductOnChart L v j μ ν
  change (∫⁻ z, w z ∂(referenceUV_wrappedCoefficientReanchor L j τ).variation) ≤ _
  calc
    _ ≤ ∫⁻ z, w z ∂τ.variation.map (referenceUV_wrapReanchor L j) :=
      lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le L j τ) le_rfl
    _ = ∫⁻ z, w z ∂τ.variation := by
      rw [lintegral_map hw (referenceUV_wrapReanchor_measurable L j)]
      exact lintegral_congr (referenceUV_torusSteinerWeight_wrap L κ j)
    _ ≤ _ := referenceUV_joinCoefficients_weightedVariation_of_ae μ ν m C hC F hF wx wy wd w
      (referenceUV_torusSteinerWeight_measurable L κ) (referenceUV_torusSteinerWeight_measurable L κ)
      hwd hw hweight

end TiltedIsing.Impl.RG
