-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchRequests
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestSibling

/-! # New-side recursive occurrences on a covariance birth -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest
open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart} {r m : ℕ}

/-- Both covariance birth kinds have the same local and recursive
requests, with the recursive request on the new chronological side. -/
theorem rootedRequest_eq_covariance (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2))
    (mark : Fin v.2.2.1.1.val.toList.length ⊕
      (Fin (d.pairs - v.2.2.1.1.val.toList.length) × Fin (d.pairs - v.2.2.1.1.val.toList.length)))
    (hm : v.2.2.2.1.2 = .inr mark) :
    let H : Hist j := fun k => Y.history k.val
    let S := rootedChildSlot d pivot v i u
    let L := rootedSiblingLocal D H (Y.source j) d pivot v i u
    let ζ := rootedSiblingFactor H d pivot v i u
    rootedRequest X Y j d pivot v u i =
      (if j ≠ 0 ∧ S.word = [] then some j else none, siblingRequests true S L ζ) := by
  intro H S L ζ
  let K : Hist j := fun k => X.history k.val
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let a := item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  have hs₀ : a.childSlot l y i = item5PinnedBranchChildRequest d.family v.2.1 p i :=
    @item5BranchAddressAt_childSlot (r + 1) d.pairs d.external m d.family v.2.1 u p
      v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2 i
  have hs : a.childSlot l y i = S := hs₀.trans
    (item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 i)
  have hsite : subword (List.ofFn p.2.val) a.1 i = S.word := congrArg Item5RemainderSlot.word hs
  have hmark : a.2.2.2.2 = .inr mark := hm
  let taggedAddr := item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1 (.inr mark)
  have ha : a = taggedAddr := congrArg
    (item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1) hm
  let z := jetKernelOneStepOccurrences taggedAddr.2.2.1 l y
  have hfields : z = p.1 := @placement_fields d.pairs d.external m u p
  let localValue (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) :=
    (Item5CenteredState.localState D).childPart H (Y.source j) S.word (v.2.2.2.1.1 i)
      d.family d.mask i z (.inr ())
  have hshape : taggedAddr.childRequests (D := D) K H (X.source j) (Y.source j) d.mask l y i =
      [.localTerm (localValue z), .newRemainder S ζ] :=
    item5_rootedBranch_covarianceChildRequests pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2
      v.2.2.1 v.2.2.2.1.1 i mark K H (X.source j) (Y.source j) d.mask
  have hlist : a.childRequests (D := D) K H (X.source j) (Y.source j) d.mask l y i =
      siblingRequests true S L ζ := by
    rw [ha, hshape, congrArg localValue hfields]
    rfl
  change childRequestTable (D := D) a K H (X.source j) (Y.source j) d.mask l y i = _
  simp only [childRequestTable, hmark, and_true, hsite, hlist]

/-- The new-side positive predecessor is indexed at its own source
pin. The occurrence equivalence commutes with restoring the parent
anchor and keeps the original segment weights and cutoff. -/
theorem rootedPositiveCovariance_equiv (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (i : Fin (r + 2))
    (mark : Fin v.2.2.1.1.val.toList.length ⊕
      (Fin (d.pairs - v.2.2.1.1.val.toList.length) × Fin (d.pairs - v.2.2.1.1.val.toList.length)))
    (hm : v.2.2.2.1.2 = .inr mark)
    {o f : ℕ} (ho : (item5AllocationSlots v.2.1 i).length = o + 1)
    (hf : (d.family.words i).length = f + 2) :
    let P := Y.addressRemainder j
    let T := D.item5PositiveAddressTransport.remainder Y j
    let p := item5BranchChildSourceSlot d.family pivot v.2.1 i ho hf (v.2.2.2.2.1 i)
    let y u := item5BranchChildSourceAnchor v.2.1 i ho (v.2.2.2.2.1 i).2
      (item5BranchAbsolutePivot u v.2.2.2.2.1 v.2.2.2.2.2 i)
    let H : Hist j := fun k => Y.history k.val
    let L := rootedSiblingLocal D H (Y.source j) d pivot v i
    let ζ := rootedSiblingFactor H d pivot v i
    ∃ e : Unit ⊕ (P (p.atAnchor 0)).Ix ≃ (rootedRequestFamily X Y j d pivot v 0 i).Ix,
      ∀ (u : Pt) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
        (κ b s t : ℝ) (a : Unit ⊕ (P (p.atAnchor 0)).Ix),
        let W := p.weight κ b s t (y u)
        trimOccurrenceMass (rootedRequestFamily X Y j d pivot v u i) F w W
            (rootedRequestEquiv X Y j d pivot v u i (e a)) =
          a.elim (fun _ => W * (Item5AddressFamily.single (L u)).cutoffMass F w)
            (fun a => ‖ζ u‖ₑ * item5RelativeOccurrenceRow P (T o) F w κ b s t (y u) ⟨p, a⟩) := by
  intro P T p y H L ζ
  let old := X.addressRemainder j
  let new := Y.addressRemainder j
  let changed := X.addressRemainderChange Y j
  let S := rootedChildSlot d pivot v i
  let R u := rootedRequest X Y j d pivot v u i
  let E u := item5RootedBranchInheritedSourceEquiv d.family pivot v.2.1 i ho hf P T
    u v.2.2.2.2.1 v.2.2.2.2.2
  have hs (u : Pt) : S u = p.atAnchor (y u) :=
    (item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u
      v.2.2.2.2.1 v.2.2.2.2.2 i).symm.trans
      (item5PinnedBranchEquiv_symm_inheritedSourceSlot d.family pivot v.2.1 i ho hf u
        v.2.2.2.2.1 v.2.2.2.2.2)
  have hword (u : Pt) : (S u).word ≠ [] := by
    intro he
    have hn : (p.atAnchor (y u)).word.length = o + 1 := List.length_ofFn
    rw [← hs u, he] at hn
    exact Nat.succ_ne_zero o hn.symm
  have htable (u : Pt) : R u = (none, siblingRequests true (S u) (L u) (ζ u)) :=
    (rootedRequest_eq_covariance X Y j d pivot v u i mark hm).trans
      (by rw [ite_eq_right (fun h => hword u h.2)])
  let e u := (Equiv.sumCongr (Equiv.refl Unit) (E u)).trans
    (siblingTableEquiv old new changed none true (S u) (L u) (ζ u) (htable u))
  refine ⟨e 0, ?_⟩
  intro u F w κ b s t a W
  have hs' : (S 0).translateSources u = S u :=
    item5RootedBranchChildRequest_restore d.family pivot v.2.1 v.2.2.2.2.1 v.2.2.2.2.2 i u
  have he := siblingTransport_restore X Y j true d pivot v i ho hf u
  have hmove : rootedRequestEquiv X Y j d pivot v u i (e 0 a) = e u a :=
    translateAddressList_siblingTableEquiv (X.translateRemainder u j) (Y.translateRemainder u j)
      (X.translateRemainderChange Y u j) none none true hs' (L 0) (L u) (ζ 0) (ζ u)
      (htable 0) (htable u) (rootedRequest_translated X Y j d pivot v u i) (E 0) (E u) he a
  rw [hmove]
  refine (trimOccurrenceMass_siblingTableEquiv old new changed none true
    (S u) (L u) (ζ u) (htable u) F w W (a.map id (E u))).trans ?_
  cases a with
  | inl => rfl
  | inr a =>
    exact congrArg (‖ζ u‖ₑ * ·) (item5RootedBranchInheritedSourceEquiv_mass_eq d.family pivot
      v.2.1 i ho hf P T u v.2.2.2.2.1 v.2.2.2.2.2 F w κ b s t a)

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
