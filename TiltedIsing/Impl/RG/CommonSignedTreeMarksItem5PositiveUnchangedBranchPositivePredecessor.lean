-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRequestTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling

/-! # Read the untouched positive child at its own source anchor -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5ChildRequest
open Item5RemainderSlot (trimOccurrenceMass)
open Item5BranchPlacementLabel (rootedChildSlot rootedSiblingLocal rootedSiblingFactor
  siblingTransport_restore)

variable {D : KernelChart} {r m : ℕ}

/-- The untouched positive predecessor is indexed at its own source
pin. The occurrence equivalence commutes with restoring the parent
anchor and keeps the original segment weights and cutoff. -/
theorem rootedPositive_equiv (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (i : Fin (r + 2))
    {o f : ℕ} (ho : (item5AllocationSlots v.2.1 i).length = o + 1)
    (hf : (d.family.words i).length = f + 2) :
    let P := X.addressRemainder j
    let T := D.item5PositiveAddressTransport.remainder X j
    let p := item5BranchChildSourceSlot d.family pivot v.2.1 i ho hf (v.2.2.2.2.1 i)
    let y u := item5BranchChildSourceAnchor v.2.1 i ho (v.2.2.2.2.1 i).2
      (item5BranchAbsolutePivot u v.2.2.2.2.1 v.2.2.2.2.2 i)
    let H : Hist j := fun k => X.history k.val
    let L := rootedSiblingLocal D H (X.source j) d pivot v.geometry i
    let ζ := rootedSiblingFactor H d pivot v.geometry i
    ∃ e : Unit ⊕ (P (p.atAnchor 0)).Ix ≃ (rootedRequestFamily X j d pivot v 0 i).Ix,
      ∀ (u : Pt) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
        (κ b s t : ℝ) (a : Unit ⊕ (P (p.atAnchor 0)).Ix),
        let W := p.weight κ b s t (y u)
        trimOccurrenceMass (rootedRequestFamily X j d pivot v u i) F w W
            (rootedRequestEquiv X j d pivot v u i (e a)) =
          a.elim (fun _ => W * (Item5AddressFamily.single (L u)).cutoffMass F w)
            (fun a => ‖ζ u‖ₑ * item5RelativeOccurrenceRow P (T o) F w κ b s t (y u) ⟨p, a⟩) := by
  intro P T p y H L ζ
  let old := X.addressRemainder j
  let new : Item5RemainderSlot → Item5AddressFamily := fun _ => .single 0
  let S := rootedChildSlot d pivot v.geometry i
  let R u := rootedRequestTable X j d pivot v u i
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
  have htable (u : Pt) : R u = (none, siblingRequests false (S u) (L u) (ζ u)) := by
    have hsite : (if j ≠ 0 ∧ (S u).word = [] then some j else none) = none :=
      ite_eq_right (fun h => hword u h.2)
    exact congrArg (fun site => (site, siblingRequests false (S u) (L u) (ζ u))) hsite
  let e (u : Pt) : Unit ⊕ (P (p.atAnchor 0)).Ix ≃ (rootedRequestFamily X j d pivot v u i).Ix :=
    (Equiv.sumCongr (Equiv.refl Unit) (E u)).trans
      (siblingTableEquiv old new new none false (S u) (L u) (ζ u) (htable u))
  refine ⟨e 0, ?_⟩
  intro u F w κ b s t a W
  have hs' : (S 0).translateSources u = S u :=
    item5RootedBranchChildRequest_restore d.family pivot v.2.1 v.2.2.2.2.1 v.2.2.2.2.2 i u
  have he := siblingTransport_restore X X j false d pivot v.geometry i ho hf u
  have hmove : rootedRequestEquiv X j d pivot v u i (e 0 a) = e u a :=
    translateAddressList_siblingTableEquiv (old := old) (new := new) (marked := new)
      (X.translateRemainder u j) (fun _ => Equiv.refl Unit) (fun _ => Equiv.refl Unit) none none false hs' (L 0) (L u) (ζ 0) (ζ u)
      (htable 0) (htable u) (rootedRequest_translated X j d pivot v u i) (E 0) (E u) he a
  have moved := congrArg (trimOccurrenceMass (rootedRequestFamily X j d pivot v u i) F w W) hmove
  refine moved.trans ((trimOccurrenceMass_siblingTableEquiv old new new none false
    (S u) (L u) (ζ u) (htable u) F w W (a.map id (E u))).trans ?_)
  cases a with
  | inl => rfl
  | inr a =>
    exact congrArg (‖ζ u‖ₑ * ·) (item5RootedBranchInheritedSourceEquiv_mass_eq d.family pivot
      v.2.1 i ho hf P T u v.2.2.2.2.1 v.2.2.2.2.2 F w κ b s t a)

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
