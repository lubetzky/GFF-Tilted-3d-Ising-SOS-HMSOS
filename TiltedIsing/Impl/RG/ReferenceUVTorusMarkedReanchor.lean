-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
import Mathlib.Tactic

/-! # Signed change of anchor of each selected vector measure

Transport the potential-weighted incoming chart, re-evaluate the
BBF density, then push forward to the surviving positions. The identity
is setwise and includes the mass of every collision diagonal.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem wrapReanchor_reanchor {I : Type*} (L : ℝ) [Fact (0 < L)]
    (j k : I) (x : I → ℝ × ℝ) :
    referenceUV_wrapReanchor L k (referenceUV_reanchor j x) =
      referenceUV_wrapReanchor L k x := by
  have h := referenceUV_reanchor_reanchor j k x
  exact congrArg (fun y => referenceUV_squareCellLift L ∘ referenceUV_toSquareTorus L ∘ y) h

private theorem wrapImages_reanchor {I : Type*} (L : ℝ) [Fact (0 < L)]
    (j k : I) (x : I → ℝ × ℝ) :
    referenceUV_wrapImages L k (referenceUV_reanchor j x) = referenceUV_wrapImages L k x := by
  funext i
  unfold referenceUV_wrapImages
  rw [wrapReanchor_reanchor]
  exact congrArg (fun z => referenceUV_liftImageIndex L z (referenceUV_wrapReanchor L k x i))
    (congrFun (referenceUV_reanchor_reanchor j k x) i)

private theorem map_withDensity_of_variation_map
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    (e : X → Y) (he : Measurable e) (hν : μ.map e = ν)
    (hv : μ.variation.map e = ν.variation) (F : Y → ℂ) (hF : Measurable F)
    (hi : ν.Integrable F) :
    ν.withDensity F (ContinuousLinearMap.mul ℝ ℂ) =
      (μ.withDensity (F ∘ e) (ContinuousLinearMap.mul ℝ ℂ)).map e := by
  have hi' : μ.Integrable (F ∘ e) := by
    change Integrable (F ∘ e) μ.variation
    apply (integrable_map_measure hF.stronglyMeasurable.aestronglyMeasurable he.aemeasurable).1
    rw [hv]
    exact hi
  ext A hA
  rw [VectorMeasure.withDensity_apply hi, VectorMeasure.map_apply _ he hA,
    VectorMeasure.withDensity_apply hi', ← hν,
    VectorMeasure.setIntegral_map he hA hF.stronglyMeasurable.aestronglyMeasurable hi']
  rfl

/-- The marked measure on the bare chart pinned at the new output slot
is the change of anchor of the measure pinned at the old slot. -/
theorem referenceUV_bareSelectedMarkedMeasure_wrapReanchor
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    let A' := referenceUV_bareSelectedCoefficient L v χ s k
    ((A'.measure.withDensity (A'.markedDensity L hL M h n S H)
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor k ∘ A'.positions)) =
      referenceUV_wrappedCoefficientReanchor L k
        ((A.measure.withDensity (A.markedDensity L hL M h n S H)
          (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions)) := by
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  let A' := referenceUV_bareSelectedCoefficient L v χ s k
  let u := referenceUV_bareOutputSites s
  let P := fun x : ReferenceUVBarePositions r q => x ∘ u
  let e := referenceUV_wrapReanchor L (u k)
  let F := A.markedDensity L hL M h n S H
  let F' := A'.markedDensity L hL M h n S H
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hμ : A.measure.map e = A'.measure ∧ A.measure.variation.map e = A'.measure.variation :=
    referenceUV_barePinnedMeasure_map_wrapReanchor L v hv (u j) (u k)
  have he : Measurable e := referenceUV_wrapReanchor_measurable L (u k)
  have hP : Measurable P := Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hpj := (referenceUV_reanchor_measurable j).comp hP
  have hpk := (referenceUV_reanchor_measurable k).comp hP
  have hF := referenceUV_bareSelectedCoefficient_marked_integrable L hL v hv χ s j M h n S hS H
  have hF' := referenceUV_bareSelectedCoefficient_marked_integrable L hL v hv χ s k M h n S hS H
  have hmF' := (referenceUV_bareSelectedCoefficient_markedContinuous L hL v χ s k M h n S hS H).measurable
  have hout : (referenceUV_reanchor k ∘ P) ∘ e =
      referenceUV_wrapReanchor L k ∘ (referenceUV_reanchor j ∘ P) := by
    funext x
    simp only [Function.comp_apply, wrapReanchor_reanchor]
    have hzero : e x (u k) = 0 := by
      change referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x (u k)-x (u k))) = 0
      rw [sub_self]
      exact referenceUV_squareCellLift_zero L
    funext i
    change e x (u i) - e x (u k) = _
    rw [hzero, sub_zero]
    rfl
  have hd (x : ReferenceUVBarePositions r q) :
      (F' ∘ e) x =
      referenceUV_liftSign (referenceUV_wrapImages L k ((referenceUV_reanchor j ∘ P) x)) * F x := by
    simp only [Function.comp_apply, wrapImages_reanchor]
    exact referenceUV_bareMarkedDensity_wrapReanchor L hL v χ s j k M h n S H x
  change (A'.measure.withDensity F' B).map (referenceUV_reanchor k ∘ P) = _
  rw [map_withDensity_of_variation_map A.measure A'.measure e he hμ.1 hμ.2 F' hmF' hF']
  have heq :
      ((A.measure.withDensity (F' ∘ e) B).map e).map (referenceUV_reanchor k ∘ P) =
        (A.measure.withDensity (F' ∘ e) B).map
          (referenceUV_wrapReanchor L k ∘ (referenceUV_reanchor j ∘ P)) := by
    ext T hT
    rw [VectorMeasure.map_apply _ hpk hT, VectorMeasure.map_apply _ he (hpk hT),
      VectorMeasure.map_apply _ ((referenceUV_wrapReanchor_measurable L k).comp hpj) hT]
    exact congrArg (fun g => (A.measure.withDensity (F' ∘ e) B) (g ⁻¹' T)) hout
  rw [heq]
  exact referenceUV_signedPushforward_of_density_transform L k A.measure F (F' ∘ e) hF _ hpj hd

/-- The entire ordered position measure, summing every retained
selection and signed BBF term, satisfies the anchor identity. -/
theorem referenceUV_torusOrderedCoefficient_wrapReanchor
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_torusOrderedCoefficient (r := r) L hL v χ α M h n k =
      referenceUV_wrappedCoefficientReanchor L k
        (referenceUV_torusOrderedCoefficient (r := r) L hL v χ α M h n j) := by
  rw [referenceUV_torusOrderedCoefficient_eq_markedTrees L hL v hv χ α M h n k,
    referenceUV_torusOrderedCoefficient_eq_markedTrees L hL v hv χ α M h n j]
  simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun S hS => ?_
  refine Finset.sum_congr rfl fun H _ => ?_
  exact referenceUV_bareSelectedMarkedMeasure_wrapReanchor L hL v hv χ s j k M h n S hS H

end TiltedIsing.Impl.RG
