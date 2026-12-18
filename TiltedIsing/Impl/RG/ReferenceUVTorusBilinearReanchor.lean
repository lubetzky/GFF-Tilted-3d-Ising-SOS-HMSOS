-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearPinning
public import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import all TiltedIsing.Impl.RG.ReferenceUVTorusMarkedReanchor
import Mathlib.Tactic

/-! # Reanchoring of the two-chirality coefficient -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem bilinearMarkedDensity_translate
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (x : ReferenceUVBarePositions r q) (t : ℝ × ℝ) :
    (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
      (fun i => x i + t) =
    (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H x := by
  unfold ReferenceUVSelectedCoefficient.markedDensity
  congr 1
  ext a b
  simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply]
  split_ifs
  · have hd : (referenceUV_bilinearSelectedCoefficient L v χ s j).blackPosition (fun i => x i+t) a -
          (referenceUV_bilinearSelectedCoefficient L v χ s j).whitePosition (fun i => x i+t) b =
        (referenceUV_bilinearSelectedCoefficient L v χ s j).blackPosition x a -
          (referenceUV_bilinearSelectedCoefficient L v χ s j).whitePosition x b :=
      add_sub_add_right_eq_sub _ _ _
    rw [hd]
  · rfl

/-- The actual finite marked BBF density at the new pinned site carries
the image character evaluated on the retained slots, even when some
retained and source slots share the same bare coordinate. -/
private theorem bilinearMarkedDensity_wrapReanchor
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (x : ReferenceUVBarePositions r q) :
    let u := referenceUV_bareOutputSites s
    (referenceUV_bilinearSelectedCoefficient L v χ s k).markedDensity L hL M h n S H
      (referenceUV_wrapReanchor L (u k) x) =
    referenceUV_liftSign (referenceUV_wrapImages L k (x ∘ u)) *
      (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H x := by
  let u := referenceUV_bareOutputSites s
  let y := fun i => x i + -x (u k)
  let a := referenceUV_wrapImages L (u k) x
  have hp : referenceUV_wrapReanchor L (u k) x =
      fun i => y i + referenceUV_imageDisplacement L (a i) := by
    funext i
    exact (referenceUV_wrapReanchor_apply_eq_add_image L (u k) x i).trans
      (by simp only [y, sub_eq_add_neg, a, referenceUV_wrapImages])
  change (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
    (referenceUV_wrapReanchor L (u k) x) = _
  rw [hp, referenceUV_bilinearMarkedDensity_add_siteImages, bilinearMarkedDensity_translate]
  rfl

/-- The marked measure on the bare chart pinned at the new output slot
is the change of anchor of the measure pinned at the old slot. -/
theorem referenceUV_bilinearSelectedMarkedMeasure_wrapReanchor
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let A := referenceUV_bilinearSelectedCoefficient L v χ s j
    let A' := referenceUV_bilinearSelectedCoefficient L v χ s k
    ((A'.measure.withDensity (A'.markedDensity L hL M h n S H)
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor k ∘ A'.positions)) =
      referenceUV_wrappedCoefficientReanchor L k
        ((A.measure.withDensity (A.markedDensity L hL M h n S H)
          (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions)) := by
  let A := referenceUV_bilinearSelectedCoefficient L v χ s j
  let A' := referenceUV_bilinearSelectedCoefficient L v χ s k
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
  have hF := referenceUV_bilinearSelectedCoefficient_marked_integrable L hL v hv χ s j M h n S hS H
  have hF' := referenceUV_bilinearSelectedCoefficient_marked_integrable L hL v hv χ s k M h n S hS H
  have hmF' := (referenceUV_bilinearSelectedCoefficient_markedContinuous L hL v χ s k M h n S hS H).measurable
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
    exact bilinearMarkedDensity_wrapReanchor L hL v χ s j k M h n S H x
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
theorem referenceUV_torusOrderedBilinearCoefficient_wrapReanchor
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_torusOrderedBilinearCoefficient (r := r) L hL v χ α M h n k =
      referenceUV_wrappedCoefficientReanchor L k
        (referenceUV_torusOrderedBilinearCoefficient (r := r) L hL v χ α M h n j) := by
  rw [referenceUV_torusOrderedBilinearCoefficient_eq_markedTrees L hL v hv χ α M h n k,
    referenceUV_torusOrderedBilinearCoefficient_eq_markedTrees L hL v hv χ α M h n j]
  simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun S hS => ?_
  refine Finset.sum_congr rfl fun H _ => ?_
  exact referenceUV_bilinearSelectedMarkedMeasure_wrapReanchor L hL v hv χ s j k M h n S hS H

/-- The mixed coefficient on the new anchor is the signed wrapping of
the coefficient on the old anchor, including on all coincidence diagonals. -/
theorem referenceUV_torusBilinearCoefficient_wrapReanchor
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h n k =
      referenceUV_wrappedCoefficientReanchor L k
        (referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h n j) := by
  unfold referenceUV_torusBilinearCoefficient referenceUV_symmetrizeBilinearCoefficient
  simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [referenceUV_wrappedMeasure_map_permutations L k p t,
    ← referenceUV_torusOrderedBilinearCoefficient_wrapReanchor L hL v hv]

/-- The weighted absolute mass of the signed cutoff difference is
independent of the anchor. -/
theorem referenceUV_torusBilinearCoefficient_sub_steinerMass_reanchor
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n p : ℕ) (κ : ℝ) (a b : Fin f ⊕ Fin q) :
    let W j := referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h n j -
      referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h p j
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W a).variation) =
      ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W b).variation := by
  intro W
  have : Nonempty (Fin f ⊕ Fin q) := ⟨a⟩
  let w := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin q) L κ
  have hW (j k : Fin f ⊕ Fin q) : W k = referenceUV_wrappedCoefficientReanchor L k (W j) := by
    dsimp only [W]
    rw [map_sub, ← referenceUV_torusBilinearCoefficient_wrapReanchor L hL v hv,
      ← referenceUV_torusBilinearCoefficient_wrapReanchor L hL v hv]
  have hle (j k : Fin f ⊕ Fin q) : (∫⁻ x, w x ∂(W k).variation) ≤
      ∫⁻ x, w x ∂(W j).variation := by
    rw [hW j k]
    refine (lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le L k (W j)) le_rfl).trans_eq ?_
    rw [lintegral_map (referenceUV_torusSteinerWeight_measurable L κ)
      (referenceUV_wrapReanchor_measurable L k)]
    exact lintegral_congr (referenceUV_torusSteinerWeight_wrap L κ k)
  exact le_antisymm (hle b a) (hle a b)

/-- Adding two bands on a common ambient cutoff expands the coefficient
into the independent-band cumulant on the same pinned position measure.
The two chiralities of every marked word are kept in all the factors. -/
theorem referenceUV_torusBilinearCoefficient_eq_splitBand
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n₁ n₂ : ℕ) (j : Fin f ⊕ Fin q) :
    referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h (n₁+n₂) j =
      referenceUV_symmetrizeBilinearCoefficient (fun c β k =>
        let A := fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
          referenceUV_bilinearSelectedCoefficient L v c s k
        ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ •
          ∑ s ∈ Finset.univ.filter (fun s => referenceUV_bilinearRetainedWord c s = β),
            (((A s).measure.withDensity ((A s).splitDensity L hL M h n₁ n₂)
              (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor k ∘ (A s).positions))) χ α j := by
  unfold referenceUV_torusBilinearCoefficient
  congr 1
  funext c β k
  exact referenceUV_anchoredCoefficient_eq_splitBand _ _ _ L hL M h n₁ n₂ k

end TiltedIsing.Impl.RG
