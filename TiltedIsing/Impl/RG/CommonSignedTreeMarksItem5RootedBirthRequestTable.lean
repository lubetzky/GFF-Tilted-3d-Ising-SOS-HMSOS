-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestSibling

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import Mathlib.Tactic

/-! # The selected child and the untouched chronological siblings at birth -/

public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest (siblingRequests)

variable {D : KernelChart} {r m : ℕ}

/-- A sibling preceding the marked child uses the new current history,
source entries and remainder. A following sibling uses all three from
the old cursor. This also preserves its original local site tag. -/
theorem rootedRequest_eq_birthSibling (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (k i : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hik : i ≠ k) :
    let Z := if i < k then Y else X
    let H : Hist j := fun t => Z.history t.val
    let S := rootedChildSlot d pivot v i u
    let L := rootedSiblingLocal D H (Z.source j) d pivot v i u
    let ζ := rootedSiblingFactor H d pivot v i u
    rootedRequest X Y j d pivot v u i =
      (if j ≠ 0 ∧ S.word = [] then some j else none, siblingRequests (decide (i < k)) S L ζ) := by
  intro Z H S L ζ
  have hR : rootedRequest X Y j d pivot v u i = rootedRequest Z Z j d pivot v u i := by
    let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
    let a := item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    let x := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    let child (U V : Item5PrimitivePrefix D) :=
      a.childRequests (D := D) (fun t : Fin (j + 1) => U.history t.val)
        (fun t : Fin (j + 1) => V.history t.val) (U.source j) (V.source j) d.mask l x i
    have ha : a.2.2.2.2 = .inl k := hk
    have hchild : child X Y = child Z Z := by
      by_cases hi : i < k <;>
        simp only [Z, hi, ite_true, ite_false, child, Item5CenteredAddress.childRequests, ha, hik]
    apply Prod.ext
    · rfl
    · exact hchild
  exact hR.trans (rootedRequest_eq_inheritedSibling_of_current Z Z j d pivot v u k i hk hik rfl rfl)

/-- The selected branch child has the local change, the ratio change
on the old predecessor and the inherited request, in that order. The
site tag is absent because the selected child is the marked endpoint. -/
theorem rootedRequest_eq_birthChild (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) :
    let H : Hist j := fun t => X.history t.val
    let K : Hist j := fun t => Y.history t.val
    let S := rootedChildSlot d pivot v k u
    let L := rootedSiblingLocal D K (Y.source j) d pivot v k u -
      rootedSiblingLocal D H (X.source j) d pivot v k u
    let ζ := rootedSiblingFactor H d pivot v k u
    let ξ := rootedSiblingFactor K d pivot v k u
    rootedRequest X Y j d pivot v u k =
      (none, [.localTerm L, .oldRemainder S (ξ - ζ), .markedRemainder S ξ]) := by
  intro H K S L ζ ξ
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let a := item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let x := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let U := a.childSlot l x k
  have hU : U = S :=
    (@item5BranchAddressAt_childSlot (r + 1) d.pairs d.external m d.family v.2.1 u p
      v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2 k).trans
      (item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u
        v.2.2.2.2.1 v.2.2.2.2.2 k)
  have hlegs {s t : Item5RemainderSlot} (he : s = t) : HEq s.legs t.legs := by
    subst t
    rfl
  have hp : jetKernelOneStepOccurrences a.2.2.1 l x = p.1 :=
    @placement_fields d.pairs d.external m u p
  have ha : a.2.2.2.2 = .inl k := hk
  let localValue (J : Hist j) Γ := (Item5CenteredState.localState D).childPart J Γ U.word
    (v.2.2.2.1.1 k) d.family d.mask k (jetKernelOneStepOccurrences a.2.2.1 l x) (.inr ())
  let scale (J : Hist j) := if v.2.2.2.1.1 k = .regular ∧ d.mask k U.legs then
    (1 + KernelChart.z J)⁻¹ ^ (U.degree / 2) else 0
  have hL J Γ : localValue J Γ = rootedSiblingLocal D J Γ d pivot v k u := by
    unfold localValue rootedSiblingLocal
    rw [congrArg Item5RemainderSlot.word hU, hp]
  have hscale J : scale J = rootedSiblingFactor J d pivot v k u := by
    have hl : U.legs = S.legs := eq_of_heq (hlegs hU)
    unfold scale rootedSiblingFactor
    change (if v.2.2.2.1.1 k = .regular ∧ d.mask k U.legs then
      (1 + KernelChart.z J)⁻¹ ^ (U.degree / 2) else 0) =
      (if v.2.2.2.1.1 k = .regular ∧ d.mask k S.legs then
        (1 + KernelChart.z J)⁻¹ ^ (S.degree / 2) else 0)
    rw [hl, congrArg Item5RemainderSlot.degree hU]
  have hcomp : a.2.2.2.1 k (Finset.mem_univ k) = v.2.2.2.1.1 k := rfl
  have hlist : a.childRequests (D := D) H K (X.source j) (Y.source j) d.mask l x k =
      [.localTerm (localValue K (Y.source j) - localValue H (X.source j)),
        .oldRemainder U (scale K - scale H), .markedRemainder U (scale K)] := by
    simp only [Item5CenteredAddress.childRequests, ha, ite_true, hcomp, localValue, scale, U]
  change childRequestTable (D := D) a H K (X.source j) (Y.source j) d.mask l x k = _
  simp only [childRequestTable, ha, decide_true, Bool.true_eq_false, and_false, ite_false,
    hlist, hL, hscale, hU, L, ξ, ζ]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
