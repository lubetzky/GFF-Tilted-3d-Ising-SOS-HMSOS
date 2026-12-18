-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
public import TiltedIsing.Impl.RG.JetKernelOneStepCoordinates
import Mathlib.Tactic

/-! # Relative fields and sources of a pinned allocation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- The physical source edge in lattice coordinates relative to its
black endpoint. This coordinate change preserves the edge direction. -/
@[expose] def item5SourceAt (x : Pt) (d : Fin 3) : CoefficientRgEdge := ((x.1, -x.2), d)

private theorem item5_anchor_eq (e : CoefficientRgEdge) : anchor e = (e.1.1, -e.1.2) := by
  simp [anchor, firstTreePlanarOccurrence, blackVertex, selectedPatchFourierCoord]

theorem item5SourceAt_anchor (x : Pt) (d : Fin 3) : anchor (item5SourceAt x d) = x := by
  rw [item5_anchor_eq]
  exact Prod.ext rfl (neg_neg _)

@[simp] theorem item5SourceAt_direction (x : Pt) (d : Fin 3) :
    (item5SourceAt x d).2 = d :=
  rfl

theorem item5SourceAt_reconstruct (e : CoefficientRgEdge) :
    item5SourceAt (anchor e) e.2 = e := by
  rw [item5_anchor_eq]
  exact Prod.ext (Prod.ext rfl (neg_neg _)) rfl

/-- A positive source word whose first labelled occurrence is pinned. -/
abbrev Item5PinnedSources (m : ℕ) (y : Pt) :=
  {e : Fin (m + 1) → CoefficientRgEdge // anchor (e 0) = y}

/-- The root child pivot is determined by the first source offset. The
other child pivots are free, including pivots of sourced children. -/
abbrev Item5SourcePivots {r m : ℕ} (owner : Fin (m + 1) → Fin r)
    (y : Pt) (offset : Fin (m + 1) → CoefficientRgEdge) :=
  {x : Fin r → Pt // anchor (offset 0) + x (owner 0) = y}

private def item5ChildRelative {L : Type*} {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) (pivot : (i : Fin r) → Fin (a.words i).length)
    (z : (i : Fin r) → Fin (a.words i).length → L × Pt) :
    JetKernelOneStepRelativeConfigurations (L := L) (X := Pt) a pivot :=
  fun i => ⟨fun j => ((z i j).1, (z i j).2 - (z i (pivot i)).2), sub_self _⟩

private def item5SourceOffset {r m : ℕ} (owner : Fin (m + 1) → Fin r)
    (x : Fin r → Pt) (e : Fin (m + 1) → CoefficientRgEdge) :
    Fin (m + 1) → CoefficientRgEdge :=
  fun j => item5SourceAt (anchor (e j) - x (owner j)) (e j).2

private def item5SourceAbsolute {r m : ℕ} (owner : Fin (m + 1) → Fin r)
    (x : Fin r → Pt) (e : Fin (m + 1) → CoefficientRgEdge) :
    Fin (m + 1) → CoefficientRgEdge :=
  fun j => item5SourceAt (anchor (e j) + x (owner j)) (e j).2

private theorem item5SourceAbsolute_offset {r m : ℕ} (owner : Fin (m + 1) → Fin r)
    (x : Fin r → Pt) (e : Fin (m + 1) → CoefficientRgEdge) :
    item5SourceAbsolute owner x (item5SourceOffset owner x e) = e := by
  funext j
  simp only [item5SourceAbsolute, item5SourceOffset, item5SourceAt_anchor,
    sub_add_cancel, item5SourceAt_direction, item5SourceAt_reconstruct]

private theorem item5SourceOffset_absolute {r m : ℕ} (owner : Fin (m + 1) → Fin r)
    (x : Fin r → Pt) (e : Fin (m + 1) → CoefficientRgEdge) :
    item5SourceOffset owner x (item5SourceAbsolute owner x e) = e := by
  funext j
  simp only [item5SourceAbsolute, item5SourceOffset, item5SourceAt_anchor,
    add_sub_cancel_right, item5SourceAt_direction, item5SourceAt_reconstruct]

/-- Reindex a complete Wick configuration and a summed source word
into relative field configurations, relative source edges and child
pivots. The unique pinned source slot fixes the root pivot. Source
labels remain indexed by occurrences even when the physical edges coincide. -/
noncomputable def item5PinnedAllocationEquiv {L : Type*} {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) (pivot : (i : Fin r) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin r) (y : Pt) :
    ((Fin N → L × Pt) × Item5PinnedSources m y) ≃
      (JetKernelOneStepRelativeConfigurations (L := L) (X := Pt) a pivot ×
        (Σ offset : Fin (m + 1) → CoefficientRgEdge, Item5SourcePivots owner y offset)) :=
  (Equiv.prodCongr (jetKernelOneStepWordEquiv a (L × Pt)) (Equiv.refl _)).trans
  { toFun := fun u =>
      let x i := (u.1 i (pivot i)).2
      (item5ChildRelative a pivot u.1,
        ⟨item5SourceOffset owner x u.2.val, ⟨x, by
          simpa only [item5SourceOffset, item5SourceAt_anchor, sub_add_cancel] using u.2.property⟩⟩)
    invFun := fun u =>
      (fun i j => (((u.1 i).val j).1, ((u.1 i).val j).2 + u.2.2.val i),
        ⟨item5SourceAbsolute owner u.2.2.val u.2.1, by
          simpa only [item5SourceAbsolute, item5SourceAt_anchor] using u.2.2.property⟩)
    left_inv := by
      rintro ⟨z, e⟩
      apply Prod.ext
      · funext i j
        exact Prod.ext rfl (sub_add_cancel _ _)
      · exact Subtype.ext (item5SourceAbsolute_offset owner _ e.val)
    right_inv := by
      rintro ⟨z, offset, x⟩
      have hp (i : Fin r) : ((z i).val (pivot i)).2 + x.val i = x.val i := by
        rw [(z i).property, zero_add]
      apply Prod.ext
      · funext i
        apply Subtype.ext
        funext j
        refine Prod.ext rfl ?_
        change ((z i).val j).2 + x.val i - (((z i).val (pivot i)).2 + x.val i) = ((z i).val j).2
        rw [hp, add_sub_cancel_right]
      · have he : item5SourceOffset owner (fun i => ((z i).val (pivot i)).2 + x.val i)
            (item5SourceAbsolute owner x.val offset) = offset := by
          simp_rw [hp]
          exact item5SourceOffset_absolute owner _ _
        exact Sigma.subtype_ext he (funext hp) }

/-- The inverse allocation restores the same field occurrences and labels
as the unweighted Wick word. -/
theorem item5PinnedAllocationEquiv_symm_word {L : Type*} {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) (pivot : (i : Fin r) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin r) (y : Pt)
    (z : JetKernelOneStepRelativeConfigurations (L := L) (X := Pt) a pivot)
    (offset : Fin (m + 1) → CoefficientRgEdge) (x : Item5SourcePivots owner y offset)
    (i : Fin r) (j : Fin (a.words i).length) :
    ((item5PinnedAllocationEquiv a pivot owner y).symm (z, ⟨offset, x⟩)).1 ((a.words i).get j) =
      (((z i).val j).1, ((z i).val j).2 + x.val i) := by
  have he := (jetKernelOneStepWordEquiv a (L × Pt)).apply_symm_apply
    (fun k l => (((z k).val l).1, ((z k).val l).2 + x.val k))
  exact congrFun (congrFun he i) j

/-- The inverse allocation restores every source relative to its child's
pivot, with the same direction as in the source word. -/
theorem item5PinnedAllocationEquiv_symm_source {L : Type*} {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) (pivot : (i : Fin r) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin r) (y : Pt)
    (z : JetKernelOneStepRelativeConfigurations (L := L) (X := Pt) a pivot)
    (offset : Fin (m + 1) → CoefficientRgEdge) (x : Item5SourcePivots owner y offset) (j : Fin (m + 1)) :
    (((item5PinnedAllocationEquiv a pivot owner y).symm (z, ⟨offset, x⟩)).2.val j) =
      item5SourceAt (anchor (offset j) + x.val (owner j)) (offset j).2 := by
  unfold item5PinnedAllocationEquiv
  rfl

end TiltedIsing.Impl.RG.Packet3
