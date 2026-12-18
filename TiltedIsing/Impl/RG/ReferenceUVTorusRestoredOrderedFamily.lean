-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusFormalRestoredReadout
import Mathlib.Tactic

/-! # Restored ordered kernels on the common carrier

The marked measures with the same retained word form one incoming
coefficient kernel. The formal exterior coordinate pairs with
these kernels directly.
-/

public section

open MeasureTheory Filter MvPowerSeries
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- Restore every marked summand of the ordered coefficient at the
specified fermion word. The measure represents the ordinary power
coefficient in the polarized coupling and source orders. -/
@[expose] noncomputable def referenceUV_torusRestoredOrderedCoefficient
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  ((r.factorial : ℝ) * (q.factorial : ℝ))⁻¹ •
    ∑ s ∈ Finset.univ.filter
      (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ s = α),
      let a := referenceUV_bareSelectedCoefficient L v χ s j
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        a.occurrences.blackVertex a.occurrences.whiteVertex,
        referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H

/-- Each restored BBF mark has finite variation before summation. -/
theorem referenceUV_restoredMarkedMeasure_finiteVariation {r q f : ℕ}
    [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    IsFiniteMeasure (referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H).variation := by
  unfold referenceUV_restoredMarkedMeasure
  rw [referenceUV_restoreLift_marked_pushforward L hL v hv χ s j M h n S hS H]
  let m := Measure.pi fun _ : Fin (2*r+q) =>
    volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let a := referenceUV_bareSelectedCoefficient L v χ s j
  let F := fun x => referenceUV_barePotentialDensity L v x * a.markedDensity L hL M h n S H x
  have hF : Integrable F m :=
    referenceUV_bareMarkedDensity_fullCell_integrable L hL v hv χ s j M h n S hS H
  have : IsFiniteMeasure (m.withDensityᵥ F).variation := by
    rw [Measure.variation_withDensityᵥ hF]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using
      (show (∫⁻ x, ‖F x‖ₑ ∂m) < ⊤ from hF.2)⟩
  change IsFiniteMeasure ((m.withDensityᵥ F).map (fun x => x ∘ referenceUV_bareOutputSites s)).variation
  infer_instance

private theorem restored_sum_finite {I Y : Type*} [MeasurableSpace Y] (s : Finset I)
    (W : I → VectorMeasure Y ℂ) (hw : ∀ i ∈ s, IsFiniteMeasure (W i).variation) :
    IsFiniteMeasure (∑ i ∈ s, W i).variation := by
  have : IsFiniteMeasure (∑ i ∈ s, (W i).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr (fun i hi => (hw i hi).measure_univ_lt_top)
  exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le s W)

/-- A restored incoming ordered coefficient has finite total variation,
as required for the product-measure contraction pairing. -/
theorem referenceUV_torusRestoredOrderedCoefficient_finiteVariation
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (referenceUV_torusRestoredOrderedCoefficient (r := r)
      L hL v χ α M h n j).variation := by
  unfold referenceUV_torusRestoredOrderedCoefficient
  have : IsFiniteMeasure (∑ s ∈ Finset.univ.filter
      (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ s = α),
      let a := referenceUV_bareSelectedCoefficient L v χ s j
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        a.occurrences.blackVertex a.occurrences.whiteVertex,
        referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H).variation := by
    apply restored_sum_finite
    intro s _
    dsimp only
    apply restored_sum_finite
    intro S hS
    exact restored_sum_finite _ _ fun H _ =>
      referenceUV_restoredMarkedMeasure_finiteVariation L hL v hv χ M h n s j S hS H
  infer_instance

/-- The restored ordered coefficient has the same value for any
surviving anchor used to construct it. -/
theorem referenceUV_torusRestoredOrderedCoefficient_anchor_eq
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_torusRestoredOrderedCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_torusRestoredOrderedCoefficient (r := r) L hL v χ α M h n k := by
  unfold referenceUV_torusRestoredOrderedCoefficient
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun S hS =>
    Finset.sum_congr rfl fun H _ => ?_
  exact referenceUV_restoredMarkedMeasure_anchor_eq L hL v hv χ M h n s j k S hS H

/-- The ordered coefficient can be paired as one measure, retaining
the exact coupling and source factorials. -/
theorem referenceUV_torusRestoredOrderedCoefficient_pair
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q)
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hT : Measurable T)
    (K : ℝ) (hK : ∀ y, ‖T y‖ ≤ K) :
    (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_torusRestoredOrderedCoefficient (r := r) L hL v χ α M h n j]) =
      ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ *
        ∑ s ∈ Finset.univ.filter
          (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
            referenceUV_bareRetainedWord χ s = α),
          let a := referenceUV_bareSelectedCoefficient L v χ s j
          ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
            a.occurrences.blackVertex a.occurrences.whiteVertex,
            ∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ;
              referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H] := by
  unfold referenceUV_torusRestoredOrderedCoefficient
  rw [VectorMeasure.integral_smul_vectorMeasure]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  have hi (s : {s // s ∈ referenceUV_bareSelections r q f})
      (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
      (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
        S.toList.length) :
      (referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H).Integrable T := by
    have := referenceUV_restoredMarkedMeasure_finiteVariation L hL v hv χ M h n s j S hS H
    exact Integrable.of_bound hT.aestronglyMeasurable K (Eventually.of_forall hK)
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun s _ =>
    VectorMeasure.Integrable.finsetSum_vectorMeasure (fun S hS =>
      VectorMeasure.Integrable.finsetSum_vectorMeasure (fun H _ => hi s S hS H)))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun S hS =>
    VectorMeasure.Integrable.finsetSum_vectorMeasure (fun H _ => hi s S hS H))]
  exact Finset.sum_congr rfl fun S hS => VectorMeasure.integral_finsetSum_vectorMeasure
    (fun H _ => hi s S hS H)

set_option backward.isDefEq.respectTransparency false in
/-- The common-carrier formal coefficient reads the ordered restored
family by one exterior test per retained word. All finite contraction
histories have already been summed into the coefficient measure. -/
theorem referenceUV_torusFormalLog_coord_eq_restoredOrderedPairings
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
    let T := fun (α : Fin u.card → Bool × Bool) => referenceUV_exteriorCoefficientTest u α Q φ
    (∀ α, Measurable (T α)) → (∀ α, ∃ C : ℝ, ∀ y, ‖T α y‖ ≤ C) →
    b * (monomialBasis d).coord u
      (coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q)))) W : Algebra.even d) =
      ∑ α, ∫ᵛ y, T α y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_torusRestoredOrderedCoefficient (r := r) L hL v χ α M h n j] := by
  classical
  intro m μ B X H heven W b Q T hT hbound
  let w := fun (s : {s // s ∈ referenceUV_bareSelections r q u.card}) =>
    referenceUV_bareRetainedWord χ s
  let F := fun (α : Fin u.card → Bool × Bool) (s : {s // s ∈ referenceUV_bareSelections r q u.card}) =>
    let a := referenceUV_bareSelectedCoefficient L v χ s j
    ∑ S ∈ wickSpanningTrees, ∑ H' ∈ compatibleContractionHistories S.toList
      a.occurrences.blackVertex a.occurrences.whiteVertex,
        ∫ᵛ y, T α y ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_restoredMarkedMeasure L hL v χ M h n s j S H']
  have hp (α : Fin u.card → Bool × Bool) :
      (∫ᵛ y, T α y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_torusRestoredOrderedCoefficient (r := r) L hL v χ α M h n j]) =
        b * ∑ s ∈ Finset.univ.filter (fun s => w s = α), F (w s) s := by
    obtain ⟨C, hC⟩ := hbound α
    refine (referenceUV_torusRestoredOrderedCoefficient_pair L hL v hv χ α M h n j
      (T α) (hT α) C hC).trans ?_
    apply congrArg (b * ·)
    refine Finset.sum_congr rfl fun s hs => ?_
    exact congrArg (fun a => F a s) ((Finset.mem_filter.mp hs).2.symm)
  have hr := referenceUV_torusFormalLog_coord_eq_restoredMarkPairings (r := r)
    L hL M h n v hv χ φ hφ u j P (fun s => hT (w s)) (fun s => hbound (w s))
  change _ = b * ∑ s, F (w s) s at hr
  rw [hr]
  simp_rw [hp, ← Finset.mul_sum]
  apply congrArg (b * ·)
  exact (Finset.sum_fiberwise_of_maps_to (g := w) (fun _ _ => Finset.mem_univ _)
    (fun s => F (w s) s)).symm

end TiltedIsing.Impl.RG
