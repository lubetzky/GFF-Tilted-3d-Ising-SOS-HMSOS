-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredInherited

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope
import Mathlib.Tactic

/-! # The inherited factor of a centered child mark -/

@[expose] public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The unchanged factors at a selected child in the ordered Wick telescope.
This coefficient is defined even when the marked child vanishes. -/
noncomputable def item5CenteredChildContext {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt) (i : Fin (r + 1)) : ℂ :=
  let child k := item5CenteredChild a mask (U k) k z
  let child' k := item5CenteredChild a mask (U' k) k z
  let C := item5CenteredCovariance g (fun k => (child k).1) z
  let siblings := ∏ k ∈ Finset.univ.erase i, if k < i then (child' k).2 else (child k).2
  let lines := ∏ k, C (jetKernelOneStepHistoryBlackEmbedding h.2.val k)
    (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)
  let residual := ∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C u h.2.val).det
  let ext := (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
    (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
  (a.wickSign * (contractionHistorySign h.2.val : ℂ)) * siblings * lines * residual * ext

/-- Selecting a child leaves its signed difference as an explicit linear
factor. The sibling, tree-line and integrated residual factors are evaluated
on the original complete centered label. -/
theorem item5_centeredAtom_child_eq_mul {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt) (i : Fin (r + 1)) :
    item5CenteredAtom a h mask g g' U U' z (.inl i) =
      item5CenteredChildContext a h mask g U U' z i *
        ((item5CenteredChild a mask (U' i) i z).2 -
          (item5CenteredChild a mask (U i) i z).2) := by
  simp only [item5CenteredAtom, item5CenteredChildContext, item5WickMarkValue, item5ProductMark,
    integral_const_mul]
  ring

/-- At a later chronological shell the selected regular child inserts the
earlier ordinary or sourced remainder difference at the original word and
placement of that child. The mask and incoming normalization act once. -/
theorem Item5PrimitivePrefix.centeredCursor_childAtom_eq_inherited {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow) {t j : ℕ} (ht : t < j)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (e : SourceWord) (owner : Fin e.length → Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent)
    (z : Fin (q + q + n) → JetLeg × Pt) (i : Fin (r + 1)) (hc : c i = .regular) :
    let A := X.replaceBefore Y t
    let B := X.replaceBefore Y (t + 1)
    let V := A.centeredPrefix F j
    let W := B.centeredPrefix F j
    let U (k : Fin (r + 1)) := V.component (j := j) (fun l => A.history l.val) (A.source j)
      (subword e owner k) (c k)
    let U' (k : Fin (r + 1)) := W.component (j := j) (fun l => B.history l.val) (B.source j)
      (subword e owner k) (c k)
    let l := fun k => (z ((a.words i).get k)).1
    let x := fun k => (z ((a.words i).get k)).2
    let N := (a.words i).length
    item5CenteredAtom a h mask (A.paired j).value (B.paired j).value U U' z (.inl i) =
      item5CenteredChildContext a h mask (A.paired j).value U U' z i *
        (if mask i l then
          (1 + (X.history j).2)⁻¹ ^ (N / 2) *
            (W.remainder (subword e owner i) N l x - V.remainder (subword e owner i) N l x)
         else 0) := by
  classical
  intro A B V W U U' l x N
  rw [item5_centeredAtom_child_eq_mul]
  congr 1
  simp only [U, U', hc, item5CenteredChild, Item5CenteredState.component]
  change (if mask i l then (W.component (j := j) (fun k => B.history k.val)
    (B.source j) (subword e owner i) .regular).regular N l x else 0) -
    (if mask i l then (V.component (j := j) (fun k => A.history k.val)
      (A.source j) (subword e owner i) .regular).regular N l x else 0) = _
  split_ifs with hm
  · exact X.centeredCursor_regularChild_sub Y F ht (subword e owner i) N l x
  · exact sub_self (0 : ℂ)

end TiltedIsing.Impl.RG.Packet3
