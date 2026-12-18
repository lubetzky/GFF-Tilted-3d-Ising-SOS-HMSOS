-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellPlacement
public import TiltedIsing.Impl.RG.ReferenceUVTorusLiftMeasure
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedPin
import TiltedIsing.Impl.Reference.LabelledRestoredHaar

/-! # Pinned torus Haar measure in the selected line coordinates -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The pinned torus integral of a marked history in vertex coordinates
equals its integral in the central cells of the selected lines. The
chosen orientations agree with the placement used by the receiving rows. -/
theorem packet8_integral_markedHistory_pinned_eq_lineCoordinates
    {r q : ℕ} {f m : Fin (r+1) → ℕ}
    (T : ℝ) [Fact (0 < T)] (root : Fin (r+1))
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (F : (∀ i, (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (hImage : ∀ y (k : Fin (r+1) → ℤ × ℤ),
      F (fun i l => y i l + referenceUV_imageDisplacement T (k i)) = F y)
    (y : ∀ i, (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) :
    let I := {i : Fin (r+1) // i ≠ root}
    let Z (z : I → ReferenceUVSquareTorus T) (i : Fin (r+1)) :=
      referenceUV_squareCellLift T (if hi : i ≠ root then z ⟨i,hi⟩ else 0)
    (∫ z, F (fun i l => y i l + Z z i)
      ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T)))) =
      ∫ x, F (nativePositionHistoryPlacement A pick H root y x)
        ∂Measure.pi (fun _ : Fin H.1.val.toList.length =>
          (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2))) := by
  classical
  intro I Z
  let S := H.1.val
  let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
  let hJ := (wickSpanningTrees_isTree H.1.property).connected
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
  let shift (z : Fin (r+1) → ℝ × ℝ) (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin (m i)) :=
    y i l + z i
  have hShift : Measurable shift :=
    Measurable.of_eval fun i => Measurable.of_eval fun _ =>
      measurable_const.add (measurable_pi_apply i)
  have hInv (z : Fin (r+1) → ℝ × ℝ) (k : Fin (r+1) → ℤ × ℤ) :
      (F ∘ shift) (fun i => z i + referenceUV_imageDisplacement T (k i)) = (F ∘ shift) z := by
    simpa only [Function.comp_apply, shift, add_assoc] using hImage (shift z) k
  have hCentral := integral_projectedTest_central T root rank hr p
    (renormalizedAnchorParent_decreases J hJ root) off fwd (F ∘ shift) (hF.comp hShift) hInv
  dsimp only at hCentral
  refine hCentral.trans ?_
  exact integral_central_reindex_neg k T _

end TiltedIsing.Impl.Reference.Packet7R1
