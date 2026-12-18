-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSignedProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import Mathlib.Tactic

/-! # Signed re-pinning of the source product

The source product of the coupling-derivative identity. Restoring the relative displacement of two source factors
uses a common lift. Reducing this lift to the chosen square applies
the image signs. The product then has the same signed anchor
transition as the cutoff coefficient family.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

private theorem vectorMap_sub {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : VectorMeasure X ℂ) (e : X → Y) :
    (μ-ν).map e = μ.map e - ν.map e :=
  (VectorMeasure.mapGm e).map_sub μ ν

private theorem vectorMap_map {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) (e : X → Y) (d : Y → Z) (he : Measurable e) (hd : Measurable d) :
    (μ.map e).map d = μ.map (d ∘ e) := by
  ext A hA
  rw [VectorMeasure.map_apply _ hd hA, VectorMeasure.map_apply _ he (hd hA),
    VectorMeasure.map_apply _ (hd.comp he) hA]
  rfl

/-- Repeated changes of pinned square compose on even coefficient
measures, including measures which charge coincidences. -/
theorem referenceUV_wrappedCoefficientReanchor_comp_of_even {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (hf : Even f) (j k : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :
    referenceUV_wrappedCoefficientReanchor L k (referenceUV_wrappedCoefficientReanchor L j μ) =
      referenceUV_wrappedCoefficientReanchor L k μ := by
  let e := referenceUV_wrapReanchor L j
  let d := referenceUV_wrapReanchor L k
  let S := referenceUV_positiveWrap L j
  let U := referenceUV_positiveWrap L k
  let T := e ⁻¹' U
  let η := μ.restrict S - μ.restrict Sᶜ
  have he : Measurable e := referenceUV_wrapReanchor_measurable L j
  have hd : Measurable d := referenceUV_wrapReanchor_measurable L k
  have hs : MeasurableSet S := referenceUV_positiveWrap_measurable L j
  have hu : MeasurableSet U := referenceUV_positiveWrap_measurable L k
  have ht : MeasurableSet T := he hu
  have hcomp : d ∘ e = d := funext (referenceUV_wrapReanchor_wrapReanchor L j k)
  have hpos : U = (T ∩ S) ∪ (Tᶜ ∩ Sᶜ) := by
    ext x
    change (referenceUV_liftSign (referenceUV_wrapImages L k x) = 1) ↔
      ((referenceUV_liftSign (referenceUV_wrapImages L k (e x)) = 1 ∧
        referenceUV_liftSign (referenceUV_wrapImages L j x) = 1) ∨
       (referenceUV_liftSign (referenceUV_wrapImages L k (e x)) ≠ 1 ∧
        referenceUV_liftSign (referenceUV_wrapImages L j x) ≠ 1))
    rw [referenceUV_wrapSign_comp_of_even L hf j k]
    change (referenceUV_liftSign (referenceUV_wrapImages L j x) *
        referenceUV_liftSign (referenceUV_wrapImages L k (e x)) = 1) ↔ _
    rcases referenceUV_wrapSign_one_or_neg_one (referenceUV_wrapImages L j x) with h₁ | h₁ <;>
      rcases referenceUV_wrapSign_one_or_neg_one (referenceUV_wrapImages L k (e x)) with h₂ | h₂ <;>
      norm_num [h₁, h₂]
  have hneg : Uᶜ = (T ∩ Sᶜ) ∪ (Tᶜ ∩ S) := by
    rw [hpos]
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
    tauto
  have hμpos : μ.restrict U = μ.restrict (T ∩ S) + μ.restrict (Tᶜ ∩ Sᶜ) := by
    rw [hpos]
    apply VectorMeasure.restrict_union _ (ht.inter hs) (ht.compl.inter hs.compl)
    exact disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
  have hμneg : μ.restrict Uᶜ = μ.restrict (T ∩ Sᶜ) + μ.restrict (Tᶜ ∩ S) := by
    rw [hneg]
    apply VectorMeasure.restrict_union _ (ht.inter hs.compl) (ht.compl.inter hs)
    exact disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
  change (((η.map e).restrict U - (η.map e).restrict Uᶜ).map d) =
    (μ.restrict U - μ.restrict Uᶜ).map d
  rw [VectorMeasure.restrict_map η he hu, VectorMeasure.restrict_map η he hu.compl,
    ← vectorMap_sub, vectorMap_map _ e d he hd, hcomp]
  congr 1
  change η.restrict T - η.restrict Tᶜ = _
  unfold η
  rw [VectorMeasure.restrict_sub, VectorMeasure.restrict_sub,
    VectorMeasure.restrict_restrict μ ht hs, VectorMeasure.restrict_restrict μ ht hs.compl,
    VectorMeasure.restrict_restrict μ ht.compl hs, VectorMeasure.restrict_restrict μ ht.compl hs.compl,
    hμpos, hμneg]
  abel

/-- The two-source product in the centered square at the specified
surviving anchor. The input factors still use their marked sources
as their pins while the displacement is integrated. -/
@[expose] noncomputable def referenceUV_torusSourceProductPinned
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (μ : VectorMeasure ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) ℂ :=
  referenceUV_wrappedCoefficientReanchor L j (referenceUV_torusSourceProductOnChart L v j μ ν)

/-- The centered source product obeys in every even output sector. -/
theorem referenceUV_torusSourceProductPinned_wrapReanchor_of_even
    {f₁ f₂ q₁ q₂ : ℕ} (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (hf : Even (f₁+f₂)) (j k : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (μ : VectorMeasure ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) ℂ) :
    referenceUV_wrappedCoefficientReanchor L k (referenceUV_torusSourceProductPinned L v j μ ν) =
      referenceUV_torusSourceProductPinned L v k μ ν := by
  unfold referenceUV_torusSourceProductPinned
  rw [referenceUV_wrappedCoefficientReanchor_comp_of_even L hf,
    ← referenceUV_torusSourceProductOnChart_reanchor L v j k]
  let η := referenceUV_torusSourceProductOnChart L v j μ ν
  let e := referenceUV_reanchor (G := ℝ × ℝ) k
  let d := referenceUV_wrapReanchor L k
  let S := referenceUV_positiveWrap L k
  have he := referenceUV_reanchor_measurable (G := ℝ × ℝ) k
  have hd := referenceUV_wrapReanchor_measurable L k
  have hs := referenceUV_positiveWrap_measurable L k
  have hr : e ⁻¹' S = S := by
    ext x
    change (referenceUV_liftSign (referenceUV_wrapImages L k (e x)) = 1) ↔
      (referenceUV_liftSign (referenceUV_wrapImages L k x) = 1)
    have h : referenceUV_wrapImages L k (e x) = referenceUV_wrapImages L k x :=
      congrArg (fun y => fun i => referenceUV_liftImageIndex L (y i)
        (referenceUV_squareCellLift L (referenceUV_toSquareTorus L (y i))))
        (referenceUV_reanchor_reanchor k k x)
    rw [h]
  have hc : d ∘ e = d := by
    funext x
    exact congrArg (fun y => referenceUV_squareCellLift L ∘ referenceUV_toSquareTorus L ∘ y)
      (referenceUV_reanchor_reanchor k k x)
  change (η.restrict S - η.restrict Sᶜ).map d =
    (((η.map e).restrict S - (η.map e).restrict Sᶜ).map d)
  rw [VectorMeasure.restrict_map η he hs, VectorMeasure.restrict_map η he hs.compl,
    Set.preimage_compl, hr, ← vectorMap_sub, vectorMap_map _ e d he hd, hc]

/-- The opposite-source product of the actual differentiated cutoff
coefficients, expressed in the centered square of the output pin. -/
@[expose] noncomputable def referenceUV_torusCoefficientSourceProductPinned
    {r₁ r₂ f₁ f₂ q₁ q₂ : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ₁ : Fin q₁ → Bool) (χ₂ : Fin q₂ → Bool)
    (α₁ : Fin f₁ → Bool × Bool) (α₂ : Fin f₂ → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :
    VectorMeasure ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) ℂ :=
  referenceUV_wrappedCoefficientReanchor L j
    (referenceUV_torusCoefficientSourceProductOnChart (r₁ := r₁) (r₂ := r₂)
      L hL v χ₁ χ₂ α₁ α₂ M h n j)

/-- The actual coefficient source product has the same signed anchor
identity as the incoming even cutoff coefficients. -/
theorem referenceUV_torusCoefficientSourceProductPinned_wrapReanchor_of_even
    {r₁ r₂ f₁ f₂ q₁ q₂ : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ₁ : Fin q₁ → Bool) (χ₂ : Fin q₂ → Bool)
    (α₁ : Fin f₁ → Bool × Bool) (α₂ : Fin f₂ → Bool × Bool)
    (hf : Even (f₁+f₂)) (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :
    referenceUV_wrappedCoefficientReanchor L k
        (referenceUV_torusCoefficientSourceProductPinned (r₁ := r₁) (r₂ := r₂)
          L hL v χ₁ χ₂ α₁ α₂ M h n j) =
      referenceUV_torusCoefficientSourceProductPinned (r₁ := r₁) (r₂ := r₂)
        L hL v χ₁ χ₂ α₁ α₂ M h n k := by
  unfold referenceUV_torusCoefficientSourceProductPinned
    referenceUV_torusCoefficientSourceProductOnChart
  exact referenceUV_torusSourceProductPinned_wrapReanchor_of_even L v hf j k _ _

end TiltedIsing.Impl.RG
