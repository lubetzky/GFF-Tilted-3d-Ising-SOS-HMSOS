-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedReanchor
import Mathlib.Tactic

/-! # The full alternating torus coefficient family

Alternation and source symmetrization commute with signed transport
because each permuted input pins the slot that becomes the output
anchor. Taking variation then pushing onto torus positions removes
the character and gives a common absolute coefficient measure.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- A slot permutation transports the pin and commutes with signed wrapping. -/
theorem referenceUV_wrappedMeasure_map_permutations {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (k : Fin f ⊕ Fin q) (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q))
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :
    referenceUV_wrappedCoefficientReanchor L k (μ.map (fun x => x ∘ p.sumCongr t)) =
      (referenceUV_wrappedCoefficientReanchor L ((p.sumCongr t) k) μ).map
        (fun x => x ∘ p.sumCongr t) := by
  let e := p.sumCongr t
  let R := fun x : (Fin f ⊕ Fin q) → ℝ × ℝ => x ∘ e
  let W := referenceUV_wrapReanchor L k
  let W' := referenceUV_wrapReanchor L (e k)
  let S := referenceUV_positiveWrap L k
  let S' := referenceUV_positiveWrap L (e k)
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply (e i)
  have hW := referenceUV_wrapReanchor_measurable L k
  have hW' := referenceUV_wrapReanchor_measurable L (e k)
  have hS := referenceUV_positiveWrap_measurable L k
  have hS' := referenceUV_positiveWrap_measurable L (e k)
  have hp : R ⁻¹' S = S' := by
    ext x
    change (referenceUV_liftSign (referenceUV_wrapImages L k (R x)) = 1) ↔
      (referenceUV_liftSign (referenceUV_wrapImages L (e k) x) = 1)
    have h : referenceUV_liftSign (referenceUV_wrapImages L k (R x)) =
        referenceUV_liftSign (referenceUV_wrapImages L (e k) x) :=
      Fintype.prod_equiv p _ _ (fun _ => rfl)
    rw [h]
  have hw : W ∘ R = R ∘ W' := rfl
  change (((μ.map R).restrict S - (μ.map R).restrict Sᶜ).map W) =
    ((μ.restrict S' - μ.restrict S'ᶜ).map W').map R
  ext T hT
  rw [VectorMeasure.map_apply _ hW hT, VectorMeasure.map_apply _ hR hT,
    VectorMeasure.map_apply _ hW' (hR hT), sub_apply, sub_apply,
    VectorMeasure.restrict_apply _ hS (hW hT), VectorMeasure.restrict_apply _ hS.compl (hW hT),
    VectorMeasure.restrict_apply _ hS' (hW' (hR hT)),
    VectorMeasure.restrict_apply _ hS'.compl (hW' (hR hT)),
    VectorMeasure.map_apply _ hR ((hW hT).inter hS),
    VectorMeasure.map_apply _ hR ((hW hT).inter hS.compl)]
  simp only [Set.preimage_inter, Set.preimage_compl]
  rw [show R ⁻¹' referenceUV_positiveWrap L k = S' from hp]
  change μ ((W ∘ R) ⁻¹' T ∩ S') - μ ((W ∘ R) ⁻¹' T ∩ S'ᶜ) =
    μ ((R ∘ W') ⁻¹' T ∩ S') - μ ((R ∘ W') ⁻¹' T ∩ S'ᶜ)
  rw [hw]

/-- The actual alternating coefficient measure satisfies the signed
 re-anchoring identity at every coupling order and both degrees. -/
theorem referenceUV_torusCoefficient_wrapReanchor
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j k : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n k =
      referenceUV_wrappedCoefficientReanchor L k
        (referenceUV_torusCoefficient (r := r) L hL v χ α M h n j) := by
  unfold referenceUV_torusCoefficient referenceUV_symmetrizeCoefficient
  simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [referenceUV_wrappedMeasure_map_permutations L k p t,
    ← referenceUV_torusOrderedCoefficient_wrapReanchor L hL v hv]

private theorem relativeTorusPositions_wrapReanchor {I : Type*} (L : ℝ) [Fact (0 < L)]
    (k a : I) (x : I → ℝ × ℝ) :
    referenceUV_relativeTorusPositions L a (referenceUV_wrapReanchor L k x) =
      referenceUV_relativeTorusPositions L a x := by
  have h : referenceUV_wrapReanchor L k x =
      fun i => x i + -x k + referenceUV_imageDisplacement L (referenceUV_wrapImages L k x i) := by
    funext i
    exact (referenceUV_wrapReanchor_apply_eq_add_image L k x i).trans (by rfl)
  rw [h, referenceUV_relativeTorusPositions_add_images]

/-- An exact signed anchor identity implies equality of the absolute
torus measure. Applying the variation bound in both directions avoids
any assumption of absolute continuity in the surviving positions. -/
theorem referenceUV_variation_map_relativeTorus_of_wrapReanchor
    {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (W : (Fin f ⊕ Fin q) → VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hW : ∀ j k, W k = referenceUV_wrappedCoefficientReanchor L k (W j))
    (a j k : Fin f ⊕ Fin q) :
    (W j).variation.map (referenceUV_relativeTorusPositions L a) =
      (W k).variation.map (referenceUV_relativeTorusPositions L a) := by
  let π := referenceUV_relativeTorusPositions L a
  have hπ := referenceUV_relativeTorusPositions_measurable L a
  have hl (i l : Fin f ⊕ Fin q) : (W l).variation.map π ≤ (W i).variation.map π := by
    have hw : π ∘ referenceUV_wrapReanchor L l = π := by
      funext x
      exact relativeTorusPositions_wrapReanchor L l a x
    have hvar : (W l).variation ≤ (W i).variation.map (referenceUV_wrapReanchor L l) := by
      rw [hW i l]
      exact referenceUV_wrappedCoefficientReanchor_variation_le L l (W i)
    exact (Measure.map_mono hvar hπ).trans_eq
      (by rw [Measure.map_map hπ (referenceUV_wrapReanchor_measurable L l), hw])
  exact le_antisymm (hl k j) (hl j k)

/-- The absolute measure on relative torus configurations is
independent of the chosen pin of the actual cutoff coefficient. -/
theorem referenceUV_torusCoefficient_variation_map_relativeTorus
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (a j k : Fin f ⊕ Fin q) :
    (referenceUV_torusCoefficient (r := r) L hL v χ α M h n j).variation.map
          (referenceUV_relativeTorusPositions L a) =
      (referenceUV_torusCoefficient (r := r) L hL v χ α M h n k).variation.map
          (referenceUV_relativeTorusPositions L a) :=
  referenceUV_variation_map_relativeTorus_of_wrapReanchor L
    (referenceUV_torusCoefficient (r := r) L hL v χ α M h n)
    (referenceUV_torusCoefficient_wrapReanchor L hL v hv χ α M h n) a j k

/-- All measurable weighted torus variations of the actual coefficient
are invariant under changing its pinned coordinate. -/
theorem referenceUV_torusCoefficient_weightedVariation_reanchor
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (a j k : Fin f ⊕ Fin q)
    (w : ((Fin f ⊕ Fin q) → ReferenceUVSquareTorus L) → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ x, w (referenceUV_relativeTorusPositions L a x)
      ∂(referenceUV_torusCoefficient (r := r) L hL v χ α M h n j).variation) =
    ∫⁻ x, w (referenceUV_relativeTorusPositions L a x)
      ∂(referenceUV_torusCoefficient (r := r) L hL v χ α M h n k).variation := by
  rw [← lintegral_map hw (referenceUV_relativeTorusPositions_measurable L a),
    referenceUV_torusCoefficient_variation_map_relativeTorus L hL v hv χ α M h n a j k,
    lintegral_map hw (referenceUV_relativeTorusPositions_measurable L a)]

end TiltedIsing.Impl.RG
