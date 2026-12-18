-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedSiblingTransport

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchRequests
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor

/-! # The original two-request table of a chronological sibling -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest

variable {D : KernelChart} {r m j : ℕ}

/-- An untouched child's complete query at the restored parent anchor. -/
noncomputable abbrev rootedChildSlot (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (i : Fin (r + 2)) (u : Pt) :=
  item5RootedBranchChildRequest d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 i

/-- The local coefficient of an untouched request on the complete Wick label. -/
noncomputable def rootedSiblingLocal (D : KernelChart) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (i : Fin (r + 2)) (u : Pt) : ℂ :=
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  (Item5CenteredState.localState D).childPart H Γ (rootedChildSlot d pivot v i u).word
    (v.2.2.2.1.1 i) d.family d.mask i p.1 (.inr ())

/-- The coefficient multiplying the earlier remainder in an untouched request. -/
noncomputable def rootedSiblingFactor (H : Hist j) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (i : Fin (r + 2)) (u : Pt) : ℂ :=
  let S := rootedChildSlot d pivot v i u
  if v.2.2.2.1.1 i = .regular ∧ d.mask i S.legs then
    (1 + KernelChart.z H)⁻¹ ^ (S.degree / 2) else 0

/-- The original request table of an untouched sibling on a shell with
common current data. Its local site tag records empty allocations at a
positive shell and follows the request through the transport. -/
theorem rootedRequest_eq_inheritedSibling_of_current (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (k i : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hik : i ≠ k)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j) :
    let H : Hist j := fun k => X.history k.val
    let S := rootedChildSlot d pivot v i u
    let L := rootedSiblingLocal D H (X.source j) d pivot v i u
    let ζ := rootedSiblingFactor H d pivot v i u
    rootedRequest X Y j d pivot v u i =
      (if j ≠ 0 ∧ S.word = [] then some j else none, siblingRequests (decide (i < k)) S L ζ) := by
  intro H S L ζ
  let K : Hist j := fun k => Y.history k.val
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let a := item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  have hlast : H (Fin.last j) = K (Fin.last j) := hh
  have hcurrent : a.childRequests (D := D) H K (X.source j) (Y.source j) d.mask l y i =
      a.childRequests (D := D) H H (X.source j) (X.source j) d.mask l y i := by
    rw [← hΓ]
    exact a.childRequests_eq_of_last (D := D) H K hlast (X.source j) d.mask l y i
  have hs₀ : a.childSlot l y i = item5PinnedBranchChildRequest d.family v.2.1 p i :=
    @item5BranchAddressAt_childSlot (r + 1) d.pairs d.external m d.family v.2.1 u p
      v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2 i
  have hs : a.childSlot l y i = S := hs₀.trans
    (item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 i)
  have hsite : subword (List.ofFn p.2.val) a.1 i = S.word := congrArg Item5RemainderSlot.word hs
  have hmark : a.2.2.2.2 = .inl k := hk
  let S₀ := a.childSlot l y i
  let z := jetKernelOneStepOccurrences a.2.2.1 l y
  let C := v.2.2.2.1.1 i
  let L₀ (e : SourceWord) := (Item5CenteredState.localState D).childPart H (X.source j) e C
    d.family d.mask i z (.inr ())
  let ζ₀ := if C = .regular ∧ d.mask i S₀.legs then (1 + KernelChart.z H)⁻¹ ^ (S₀.degree / 2) else 0
  let req (s : Item5RemainderSlot) (f : ℂ) :=
    if i < k then Item5ChildRequest.newRemainder s f else .oldRemainder s f
  have hfields : z = p.1 := @placement_fields d.pairs d.external m u p
  have hparts {p q : Item5RemainderSlot} (h : p = q) : HEq p.legs q.legs := by
    subst q
    rfl
  have hlegs : S₀.legs = S.legs := eq_of_heq (hparts hs)
  have hz : ζ₀ = ζ := by
    unfold ζ₀ ζ rootedSiblingFactor
    rw [hlegs, congrArg Item5RemainderSlot.degree hs]
  have hlocal : L₀ S₀.word = L := by
    unfold L₀ L rootedSiblingLocal
    rw [congrArg Item5RemainderSlot.word hs, hfields]
  have hshape : a.childRequests (D := D) H H (X.source j) (X.source j) d.mask l y i =
      [.localTerm (L₀ S₀.word), req S₀ ζ₀] :=
    a.inheritedSibling_requests_eq (D := D) H (X.source j) d.mask l y k i hmark hik
  have hlist : a.childRequests (D := D) H H (X.source j) (X.source j) d.mask l y i =
      siblingRequests (decide (i < k)) S L ζ := by
    rw [hshape, hlocal, congrArg₂ req hs hz]
    by_cases hlt : i < k <;>
      simp only [req, siblingRequests, hlt, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
  change childRequestTable (D := D) a H K (X.source j) (Y.source j) d.mask l y i = _
  unfold childRequestTable
  simp only [hmark, hik, decide_false, and_true, hsite, hcurrent, hlist]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
