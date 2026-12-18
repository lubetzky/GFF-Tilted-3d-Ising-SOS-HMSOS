-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearRestored
import all TiltedIsing.Impl.RG.ReferenceUVTorusBilinearRestored
import all TiltedIsing.Impl.RG.ReferenceUVTorusBilinearExteriorPair
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellAnchoring
import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearReanchor
import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import Mathlib.Tactic

/-! # Signed pinning of the restored mixed source
The exact return to the pinned chart retains the antiperiodic sign
and the area of the common Haar coordinate.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Complex product tests satisfying the character pair with
the restored marked measure as the pinned pairing times the area. -/
private theorem bilinearRestoredMarkedMeasure_pair_eq_area_mul_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hT : Measurable T)
    (K : ℝ) (hK : ∀ y, ‖T y‖ ≤ K)
    (hInv : ∀ z t a, T (fun i => z i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign a * T z) :
    let u := referenceUV_bareOutputSites s
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
    (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s j S H]) =
      (L : ℂ)^2 * ∫ x, T (x ∘ u) * (P x * D x) ∂referenceUV_bareHaarOnLift L (u j) := by
  intro u P D
  let F := fun x => P x * D x
  have hkeep : Measurable (fun x : ReferenceUVBarePositions r q => x ∘ u) :=
    Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hF := bilinearMarkedDensity_fullCell_integrable L hL v hv χ s j M h n S hS H
  unfold referenceUV_bilinearRestoredMarkedMeasure
  rw [referenceUV_bilinearRestoreLift_marked_pushforward L hL v hv χ s j M h n S hS H,
    referenceUV_pair_projectedDensity _ F hF _ hkeep T hT K hK]
  exact referenceUV_bilinearMarkedTest_fullLift_eq_area_mul_pinned L hL v χ s j M h n S H T hInv
    (hF.bdd_mul (hT.comp hkeep).aestronglyMeasurable (Filter.Eventually.of_forall fun x => hK (x ∘ u)))

/-- A bounded test on pinned relative coordinates may be arbitrary.
Pulling it back with the chart sign gives the required character,
so pairing a restored marked measure contributes exactly the area
factor times the pinned signed integral. -/
private theorem bilinearRestoredMarkedMeasure_pair_wrapped_eq_area_mul_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (g : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hg : Measurable g)
    (K : ℝ) (hK : ∀ y, ‖g y‖ ≤ K) :
    let T := fun y => referenceUV_liftSign (referenceUV_wrapImages L k y) *
      g (referenceUV_wrapReanchor L k y)
    let u := referenceUV_bareOutputSites s
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
    (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s j S H]) =
      (L : ℂ)^2 * ∫ x, T (x ∘ u) * (P x * D x) ∂referenceUV_bareHaarOnLift L (u j) := by
  intro T u P D
  have hsign : Measurable (fun y => referenceUV_liftSign (referenceUV_wrapImages L k y)) := by
    let sign := fun a : (Fin f ⊕ Fin q) → ℤ × ℤ => referenceUV_liftSign a
    exact (measurable_of_countable sign).comp (referenceUV_wrapImages_measurable L k)
  have hT : Measurable T := hsign.mul (hg.comp (referenceUV_wrapReanchor_measurable L k))
  have hb (y) : ‖T y‖ ≤ K := by
    have hs : ‖referenceUV_liftSign (referenceUV_wrapImages L k y)‖ = 1 := by
      simpa using congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_wrapImages L k y))
    change ‖referenceUV_liftSign (referenceUV_wrapImages L k y) * g (referenceUV_wrapReanchor L k y)‖ ≤ K
    rw [norm_mul, hs, one_mul]
    exact hK _
  have hInv (z : (Fin f ⊕ Fin q) → ℝ × ℝ) (t : ℝ × ℝ) (a : Fin f ⊕ Fin q → ℤ × ℤ) :
      T (fun i => z i + t + referenceUV_imageDisplacement L (a i)) =
        referenceUV_liftSign a * T z := by
    unfold T
    rw [referenceUV_wrapReanchor_add_images,
      referenceUV_wrapSign_add_images_of_even L (referenceUV_bareSelection_even s), mul_assoc]
  exact bilinearRestoredMarkedMeasure_pair_eq_area_mul_pinned
    L hL v hv χ M h n s j S hS H T hT K hb hInv

/-- Restoring and pinning a marked measure on the central cell multiplies
the wrapped pinned pushforward by the area of the torus. -/
private theorem bilinearRestoredMarkedMeasure_wrapped_eq_area_smul_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let u := referenceUV_bareOutputSites s
    let F := fun x => referenceUV_barePotentialDensity L v x *
      (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H x
    referenceUV_wrappedCoefficientReanchor L k
      (referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s j S H) =
      (L : ℂ)^2 • referenceUV_wrappedCoefficientReanchor L k
        (((referenceUV_bareHaarOnLift L (u j)).withDensityᵥ F).map fun x => x ∘ u) := by
  classical
  intro u F
  let m := referenceUV_bareHaarOnLift L (u j)
  let keep := fun x : ReferenceUVBarePositions r q => x ∘ u
  let Y := (Fin f ⊕ Fin q) → ℝ × ℝ
  let R := referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s j S H
  let A := (m.withDensityᵥ F).map keep
  let W := referenceUV_wrappedCoefficientReanchor L k
  have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hF : Integrable F m :=
    pinnedHaar_integrable_continuous L hL (u j) F
      ((barePotential_continuous L v hv).mul
        (referenceUV_bilinearSelectedCoefficient_markedContinuous L hL v χ s j M h n S hS H))
  have : IsFiniteMeasure R.variation :=
    referenceUV_bilinearRestoredMarkedMeasure_finiteVariation L hL v hv χ M h n s j S hS H
  have : IsFiniteMeasure (m.withDensityᵥ F).variation := by
    rw [Measure.variation_withDensityᵥ hF]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using
      (show (∫⁻ x, ‖F x‖ₑ ∂m) < ⊤ from hF.2)⟩
  have : IsFiniteMeasure A.variation := by
    unfold A
    infer_instance
  change W R = (L : ℂ)^2 • W A
  ext E hE
  let g : Y → ℝ := E.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hE
  have hb (y : Y) : ‖g y‖ ≤ 1 := by by_cases hy : y ∈ E <;> simp [g, hy]
  let b := g ∘ referenceUV_wrapReanchor L k
  let U := referenceUV_positiveWrap L k
  let p := U.piecewise b (-b)
  have hp : Measurable p := (hg.comp (referenceUV_wrapReanchor_measurable L k)).piecewise
    (referenceUV_positiveWrap_measurable L k) (hg.comp (referenceUV_wrapReanchor_measurable L k)).neg
  have hpb (x : Y) : ‖p x‖ ≤ 1 := by
    by_cases hx : x ∈ U <;> simpa [p, hx, b] using hb (referenceUV_wrapReanchor L k x)
  have hcast (x : Y) : (p x : ℂ) =
      referenceUV_liftSign (referenceUV_wrapImages L k x) * (g (referenceUV_wrapReanchor L k x) : ℂ) := by
    by_cases hx : x ∈ U
    · have hs : referenceUV_liftSign (referenceUV_wrapImages L k x) = 1 := hx
      simp [p, hx, b, hs]
    · have hs : referenceUV_liftSign (referenceUV_wrapImages L k x) = -1 :=
        (referenceUV_wrapSign_one_or_neg_one _).resolve_left hx
      simp [p, hx, b, hs]
  have hpair (τ : VectorMeasure Y ℂ) [IsFiniteMeasure τ.variation] :
      (W τ) E = ∫ᵛ x, (p x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; τ] := by
    have : IsFiniteMeasure (W τ).variation :=
      isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L k τ)
    rw [referenceUV_pair_ofReal τ p (Integrable.of_bound hp.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hpb))]
    rw [← referenceUV_wrappedCoefficientReanchor_pair L k τ g hg 1 hb]
    change _ = ∫ᵛ x, E.indicator (fun _ => (1 : ℝ)) x ∂•(W τ)
    rw [VectorMeasure.integral_indicator_const]
    · simp
    · exact hE
  rw [smul_apply, hpair R, hpair A]
  have hgc : Measurable (fun x => (g x : ℂ)) := Complex.continuous_ofReal.measurable.comp hg
  have hpc : Measurable (fun x => (p x : ℂ)) := Complex.continuous_ofReal.measurable.comp hp
  have hbc (x : Y) : ‖(g x : ℂ)‖ ≤ 1 := by simpa using hb x
  have hpbc (x : Y) : ‖(p x : ℂ)‖ ≤ 1 := by simpa using hpb x
  rw [referenceUV_pair_projectedDensity m F hF keep hkeep _ hpc 1 hpbc]
  simp_rw [hcast]
  exact bilinearRestoredMarkedMeasure_pair_wrapped_eq_area_mul_pinned
    L hL v hv χ M h n s j k S hS H _ hgc 1 hbc

/-- Pinning a restored marked contribution recovers the actual
selected spatial coefficient with the torus-area factor. -/
private theorem bilinearRestoredMarkedMeasure_wrapped_eq_selected
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let a := referenceUV_bilinearSelectedCoefficient L v χ s k
    referenceUV_wrappedCoefficientReanchor L k
      (referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s j S H) =
      (L : ℂ)^2 • ((a.measure.withDensity (a.markedDensity L hL M h n S H)
        (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor k ∘ a.positions)) := by
  intro a
  rw [bilinearRestoredMarkedMeasure_wrapped_eq_area_smul_pinned L hL v hv χ M h n s j k S hS H,
    ← bilinearSelectedMarkedPushforward_eq_densityPushforward L hL v hv χ M h n s j S hS H]
  congr 1
  exact (referenceUV_bilinearSelectedMarkedMeasure_wrapReanchor L hL v hv χ s j k M h n S hS H).symm

/-- The restored ordered coefficient agrees with the actual pinned
ordered coefficient, with the exact torus-area normalization. -/
private theorem bilinearRestoredOrderedCoefficient_wrapped_eq_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_wrappedCoefficientReanchor L k
      (referenceUV_torusRestoredOrderedBilinearCoefficient (r := r) L hL v χ α M h n j) =
      (L : ℂ)^2 • referenceUV_torusOrderedBilinearCoefficient (r := r) L hL v χ α M h n k := by
  rw [referenceUV_torusOrderedBilinearCoefficient_eq_markedTrees L hL v hv χ α M h n k]
  unfold referenceUV_torusRestoredOrderedBilinearCoefficient
  let c := ((r.factorial : ℝ) * (q.factorial : ℝ))⁻¹
  have hcast : (c : ℂ) = ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ := by
    simp [c]
  have hreal (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) : c • μ = (c : ℂ) • μ := by
    ext T hT
    simp only [smul_apply, Complex.real_smul, smul_eq_mul]
  rw [show ((r.factorial : ℝ) * (q.factorial : ℝ))⁻¹ = c from rfl, hreal, ← hcast,
    referenceUV_wrappedCoefficientReanchor_smul, smul_comm ((L : ℂ)^2) (c : ℂ)]
  congr 1
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun S hS => ?_
  exact Finset.sum_congr rfl fun H _ =>
    bilinearRestoredMarkedMeasure_wrapped_eq_selected L hL v hv χ M h n s j k S hS H

/-- The projected restored and pinned families differ by exactly the
common Haar translation. The fermion signs commute with this projection. -/
theorem referenceUV_torusRestoredBilinearCoefficient_wrapped_eq_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_wrappedCoefficientReanchor L k
      (referenceUV_torusRestoredBilinearCoefficient (r := r) L hL v χ α M h n j) =
      (L : ℂ)^2 • referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h n k := by
  unfold referenceUV_torusRestoredBilinearCoefficient referenceUV_torusBilinearCoefficient referenceUV_symmetrizeBilinearCoefficient
  simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  rw [smul_comm ((L : ℂ)^2)]
  congr 1
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  rw [referenceUV_wrappedMeasure_map_permutations,
    bilinearRestoredOrderedCoefficient_wrapped_eq_pinned L hL v hv]
  rw [VectorMeasure.map_smul, smul_comm]

end TiltedIsing.Impl.RG
