-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBarePotentialChart
import Mathlib.Tactic

/-! # Signed pushforward into a new pinned square

The transition sign is real and has values one and minus one. Its
action on complex measures is the difference of two restrictions.
This form commutes directly with finite sums and output projections.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

theorem referenceUV_wrapSign_one_or_neg_one {f q : ℕ} (a : Fin f ⊕ Fin q → ℤ × ℤ) :
    referenceUV_liftSign a = 1 ∨ referenceUV_liftSign a = -1 := by
  have h : referenceUV_liftSign a ^ 2 = 1 := by
    unfold referenceUV_liftSign
    rw [pow_two, ← Finset.prod_mul_distrib]
    simp only [← pow_two, referenceUV_imageSign_sq, Finset.prod_const_one]
  exact sq_eq_one_iff.mp h

/-- The set where the fermion character of the new pinned chart is one. -/
@[expose] noncomputable def referenceUV_positiveWrap {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (k : Fin f ⊕ Fin q) : Set ((Fin f ⊕ Fin q) → ℝ × ℝ) :=
  {x | referenceUV_liftSign (referenceUV_wrapImages L k x) = 1}

theorem referenceUV_positiveWrap_measurable {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (k : Fin f ⊕ Fin q) : MeasurableSet (referenceUV_positiveWrap L k) := by
  let F := fun x : (Fin f ⊕ Fin q) → ℤ × ℤ => referenceUV_liftSign x
  have hF : Measurable F := measurable_of_countable F
  exact (hF.comp (referenceUV_wrapImages_measurable L k)) (measurableSet_singleton 1)

/-- The actual change of pin on a vector measure in the central
square. The two restrictions apply the sign before the position map. -/
@[expose] noncomputable def referenceUV_wrappedCoefficientReanchor {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (k : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ →+
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  (VectorMeasure.mapGm (referenceUV_wrapReanchor L k)).comp
    (VectorMeasure.restrictGm (referenceUV_positiveWrap L k) -
      VectorMeasure.restrictGm (referenceUV_positiveWrap L k)ᶜ)

theorem referenceUV_wrappedCoefficientReanchor_smul {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (k : Fin f ⊕ Fin q) (c : ℂ)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :
    referenceUV_wrappedCoefficientReanchor L k (c • μ) =
      c • referenceUV_wrappedCoefficientReanchor L k μ := by
  change (((c • μ).restrict _ - (c • μ).restrict _).map (referenceUV_wrapReanchor L k)) =
    c • ((μ.restrict _ - μ.restrict _).map (referenceUV_wrapReanchor L k))
  simp [← smul_sub]

/-- Applying an image sign and pushing a coefficient to the new square
can only decrease its variation relative to the unsigned pushforward. -/
theorem referenceUV_wrappedCoefficientReanchor_variation_le {f q : ℕ} (L : ℝ)
    [Fact (0 < L)] (k : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :
    (referenceUV_wrappedCoefficientReanchor L k μ).variation ≤
      μ.variation.map (referenceUV_wrapReanchor L k) := by
  let S := referenceUV_positiveWrap L k
  have hS := referenceUV_positiveWrap_measurable L k
  have hvar : (μ.restrict S - μ.restrict Sᶜ).variation ≤ μ.variation := by
    calc
      _ ≤ (μ.restrict S).variation + (μ.restrict Sᶜ).variation :=
        VectorMeasure.variation_sub_le
      _ = _ := by
        rw [VectorMeasure.variation_restrict hS, VectorMeasure.variation_restrict hS.compl,
          Measure.restrict_add_restrict_compl hS]
  exact VectorMeasure.variation_map_le.trans
    (Measure.map_mono hvar (referenceUV_wrapReanchor_measurable L k))

open scoped Classical in
private theorem withDensity_piecewiseSign {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (E : Set X) (hE : MeasurableSet E)
    (F : X → ℂ) (hF : μ.Integrable F) :
    μ.withDensity (fun x => if x ∈ E then F x else -F x) (ContinuousLinearMap.mul ℝ ℂ) =
      (μ.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).restrict E -
        (μ.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).restrict Eᶜ := by
  classical
  let G := fun x => if x ∈ E then F x else -F x
  have hG : μ.Integrable G := by
    change Integrable (E.piecewise F (-F)) μ.variation
    have hFi : Integrable F μ.variation := hF
    exact Integrable.piecewise hE.nullMeasurableSet hFi.integrableOn hFi.neg.integrableOn
  ext A hA
  rw [VectorMeasure.withDensity_apply hG, sub_apply,
    VectorMeasure.restrict_apply _ hE hA, VectorMeasure.restrict_apply _ hE.compl hA,
    VectorMeasure.withDensity_apply hF, VectorMeasure.withDensity_apply hF,
    ← VectorMeasure.setIntegral_inter_add_sdiff hA hE hG.restrict]
  have h₁ : Set.EqOn G F (A ∩ E) := fun x hx => ite_eq_left hx.2
  have h₂ : Set.EqOn G (fun x => -F x) (A \ E) := fun x hx => ite_eq_right hx.2
  rw [VectorMeasure.setIntegral_congr_fun h₁, VectorMeasure.setIntegral_congr_fun h₂]
  change _ + ∫ᵛ x, (-F) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.restrict (A \ E)] = _
  rw [VectorMeasure.integral_neg, ← sub_eq_add_neg]
  rfl

/-- Transport a selected contribution when its pulled-back density
acquires exactly the character of the output position map. -/
theorem referenceUV_signedPushforward_of_density_transform
    {X : Type*} [MeasurableSpace X] {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (k : Fin f ⊕ Fin q)
    (μ : VectorMeasure X ℂ) (F G : X → ℂ) (hF : μ.Integrable F)
    (p : X → (Fin f ⊕ Fin q) → ℝ × ℝ) (hp : Measurable p)
    (hG : ∀ x, G x = referenceUV_liftSign (referenceUV_wrapImages L k (p x)) * F x) :
    ((μ.withDensity G (ContinuousLinearMap.mul ℝ ℂ)).map
      (referenceUV_wrapReanchor L k ∘ p)) =
      referenceUV_wrappedCoefficientReanchor L k
        ((μ.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).map p) := by
  classical
  let S := referenceUV_positiveWrap L k
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hS := referenceUV_positiveWrap_measurable L k
  have hpiece : G = fun x => if x ∈ p ⁻¹' S then F x else -F x := by
    funext x
    rw [hG]
    by_cases hx : x ∈ p ⁻¹' S
    · change referenceUV_liftSign _ = 1 at hx
      simp [hx, show p x ∈ S from hx]
    · have hh : referenceUV_liftSign (referenceUV_wrapImages L k (p x)) = -1 :=
        (referenceUV_wrapSign_one_or_neg_one _).resolve_left hx
      simp [hh, hx]
  rw [hpiece, withDensity_piecewiseSign μ (p ⁻¹' S) (hp hS) F hF]
  change ((_ - _ : VectorMeasure X ℂ).map _) = ((_ - _ : VectorMeasure _ ℂ).map _)
  ext A hA
  have hwrap := referenceUV_wrapReanchor_measurable L k
  rw [VectorMeasure.map_apply _ (hwrap.comp hp) hA, VectorMeasure.map_apply _ hwrap hA,
    sub_apply, sub_apply]
  simp only [VectorMeasure.restrictGm_apply]
  rw [VectorMeasure.restrict_apply _ (hp hS) ((hwrap.comp hp) hA),
    VectorMeasure.restrict_apply _ (hp hS).compl ((hwrap.comp hp) hA),
    VectorMeasure.restrict_apply _ hS (hwrap hA), VectorMeasure.restrict_apply _ hS.compl (hwrap hA),
    VectorMeasure.map_apply _ hp ((hwrap hA).inter hS),
    VectorMeasure.map_apply _ hp ((hwrap hA).inter hS.compl)]
  rfl

end TiltedIsing.Impl.RG
