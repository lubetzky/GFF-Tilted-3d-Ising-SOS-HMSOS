-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredWedgePairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedLog
import Mathlib.Tactic

/-! # The common-carrier coefficient paired on the restored cell

The formal shell action is read by the sum of signed restored
marked coefficient measures at the final band. The same identity
reads the intermediate band by choosing that band as the output.
-/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- The restoration of a single marked density, evaluated on
all lifted positions of its retained coefficient. -/
@[expose] noncomputable def referenceUV_restoredMarkedMeasure
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  let K := referenceUV_bareOutputSites s
  let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
  let D := (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
  let μ := (volume : Measure (ReferenceUVSquareTorus L)).prod (referenceUV_bareHaarOnLift L (K j))
  (μ.withDensityᵥ (fun p =>
    referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ K) * (P p.2 * D p.2))).map
      (fun p => referenceUV_restoreLift L p ∘ K)

/-- Restoring a marked coefficient removes the choice of its pin. -/
theorem referenceUV_restoredMarkedMeasure_anchor_eq {r q f : ℕ}
    [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j k : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H =
      referenceUV_restoredMarkedMeasure L hL v χ M h n s k S H := by
  exact (referenceUV_restoreLift_marked_pushforward L hL v hv χ s j M h n S hS H).trans
    (referenceUV_restoreLift_marked_pushforward L hL v hv χ s k M h n S hS H).symm

/-- Complex product tests satisfying the character pair with
the restored marked measure as the pinned pairing times the area. -/
theorem referenceUV_restoredMarkedMeasure_pair_eq_area_mul_pinned
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hT : Measurable T)
    (K : ℝ) (hK : ∀ y, ‖T y‖ ≤ K)
    (hInv : ∀ z t a, T (fun i => z i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign a * T z) :
    let u := referenceUV_bareOutputSites s
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := (referenceUV_bareSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
    (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H]) =
      (L : ℂ)^2 * ∫ x, T (x ∘ u) * (P x * D x) ∂referenceUV_bareHaarOnLift L (u j) := by
  intro u P D
  let F := fun x => P x * D x
  have hkeep : Measurable (fun x : ReferenceUVBarePositions r q => x ∘ u) :=
    Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hF := referenceUV_bareMarkedDensity_fullCell_integrable L hL v hv χ s j M h n S hS H
  unfold referenceUV_restoredMarkedMeasure
  rw [referenceUV_restoreLift_marked_pushforward L hL v hv χ s j M h n S hS H,
    referenceUV_pair_projectedDensity _ F hF _ hkeep T hT K hK]
  exact referenceUV_bareMarkedTest_fullLift_eq_area_mul_pinned L hL v χ s j M h n S H T hInv
    (hF.bdd_mul (hT.comp hkeep).aestronglyMeasurable (Filter.Eventually.of_forall fun x => hK (x ∘ u)))

set_option backward.isDefEq.respectTransparency false in
/-- The formal coefficient of the direct band on the common carrier
equals the normalized sum of the exterior pairings with its actual
restored marked measures. The pairing retains each source test and
each field occurrence, including repeated positions. -/
theorem referenceUV_torusFormalLog_coord_eq_restoredMarkPairings
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) =>
      Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let B := referenceUV_bareSpatialVertex L hL M v χ φ
    let X := fun i => ∫ z, B i z ∂μ i
    let H := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let heven : ∀ i, GrassmannEven (X i) := fun i => (H i).2
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL h (h+(n : ℤ)) M P X heven)
    let b := ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹
    let Q := fun (α : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M α.1 α.2 x)
    let T := fun s : {s // s ∈ referenceUV_bareSelections r q u.card} =>
      referenceUV_exteriorCoefficientTest u (referenceUV_bareRetainedWord χ s) Q φ
    (∀ s, Measurable (T s)) → (∀ s, ∃ C : ℝ, ∀ y, ‖T s y‖ ≤ C) →
    b * (monomialBasis d).coord u
      (coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q)))) W : Algebra.even d) =
      b * ∑ s, ∑ S ∈ wickSpanningTrees, ∑ H' ∈ compatibleContractionHistories S.toList
        (referenceUV_bareSelectedCoefficient L v χ s j).occurrences.blackVertex
        (referenceUV_bareSelectedCoefficient L v χ s j).occurrences.whiteVertex,
          ∫ᵛ y, T s y ∂[ContinuousLinearMap.mul ℝ ℂ;
            referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H'] := by
  intro m μ B X H heven W b Q T hT hbound
  have hread := referenceUV_torusShellStep_coord_eq_bareMarkedIntegrals (r := r)
    L hL M h n h v hv χ φ hφ u j P
  dsimp only at hread
  rw [referenceUV_torusFormalLog_shellStep_commonCarrier] at hread
  refine hread.trans (congrArg (b * ·) ?_)
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun S hS =>
    Finset.sum_congr rfl fun H' _ => ?_
  obtain ⟨C, hC⟩ := hbound s
  exact (referenceUV_restoreLift_marked_pair_exterior L hL v hv χ M h n u s j S hS H'
    Q φ (hT s) C hC).symm

end TiltedIsing.Impl.RG
