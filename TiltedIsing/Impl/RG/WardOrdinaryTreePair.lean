-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryHaarImages
public import TiltedIsing.Impl.Reference.PositionShellPlacement
import all TiltedIsing.Impl.Reference.SelectedCenteredPinnedPair
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedPin
import TiltedIsing.Impl.Reference.LabelledRestoredHaar
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- The pinned ordinary Haar pairing in coherent central tree coordinates,
for any joint probe with the period signs of the original field slots. -/
theorem wardOrdinaryHistory_pair_eq_central_of_images
    {r q t : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (T : ℝ) [Fact (0 < T)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (word : (∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) → ℂ) (hw : Measurable word)
    (C : ℝ) (hC : ∀ x, ‖word x‖ ≤ C)
    (hImages : ∀ y (k : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℤ × ℤ),
      word (fun i l => y i l + referenceUV_imageDisplacement T (k i l)) =
        (∏ i, ∏ l : Fin (f i), referenceDensityTorusImageSign (k i (.inl l))) * word y) :
    let V (i : Fin (r+1)) := if i = root then U i else referenceUV_restoreCoefficient T (U i)
    let vol := Measure.pi (fun _ : Fin H.1.val.toList.length =>
      (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2)))
    (∫ᵛ y, word y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V]) =
      ∫ᵛ y, (∫ x, word (nativePositionHistoryPlacement A pick H root y x) ∂vol)
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U] := by
  classical
  intro V vol
  have h := wardCoefficientProduct_pair_of_ordinaryHaar_of_images T root U word hw C hC hImages
  rw [show (∫ᵛ y, word y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V]) =
    _ from h]
  congr 1
  funext y
  let S := H.1.val
  let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1)
    (fun e : ForestPair (Fin (r+1)) => e.1.2) S
  let hJ := (wickSpanningTrees_isTree H.1.property).connected
  let I := {i : Fin (r+1) // i ≠ root}
  let p := renormalizedAnchorParent J hJ root
  let k := jetKernelOneStepParentLineIndex S H.1.property root
  let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
  let w (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
  let off (i : I) := y (b i).1 (.inl (b i).2) - y (w i).1 (.inl (w i).2)
  let fwd (i : I) : Bool := decide ((b i).1 = i.val)
  let rank (i : Fin (r+1)) := J.dist i root
  have hr (i : Fin (r+1)) (hi : i ≠ root) : rank root < rank i := by
    simp only [rank, SimpleGraph.dist_self]
    exact hJ.pos_dist_of_ne hi
  have hp := renormalizedAnchorParent_decreases J hJ root
  let shift (z : Fin (r+1) → ℝ × ℝ) (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin (src i)) :=
    y i l + z i
  have hSlot (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin (src i)) : Measurable (fun z => shift z i l) :=
    measurable_const.add (measurable_pi_apply i)
  have hShift : Measurable shift :=
    Measurable.of_eval fun i => Measurable.of_eval (hSlot i)
  have hTest : Measurable (word ∘ shift) :=
    Measurable.comp (g := word) (f := shift) hw hShift
  have hImage (z : Fin (r+1) → ℝ × ℝ) (n : Fin (r+1) → ℤ × ℤ) :
      (word ∘ shift) (fun i => z i + referenceUV_imageDisplacement T (n i)) = (word ∘ shift) z := by
    have h := hImages (shift z) (fun i _ => n i)
    change word (fun i l => y i l + z i + referenceUV_imageDisplacement T (n i)) =
      (∏ i, ∏ _ : Fin (f i), referenceDensityTorusImageSign (n i)) * word (shift z) at h
    simp only [Function.comp_apply, shift, ← add_assoc, h]
    rw [Finset.prod_eq_one (fun i _ => even_image_product (hf i) (n i)), one_mul]
  have hCentral := integral_projectedTest_central T root rank hr p hp off fwd (word ∘ shift) hTest hImage
  refine hCentral.trans ?_
  exact integral_central_reindex_neg k T _

end TiltedIsing.Impl.RG.Weak51.WardMerger
