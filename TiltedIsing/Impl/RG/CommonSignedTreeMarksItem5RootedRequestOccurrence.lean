-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestRestore
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedExteriorRow

/-! # Recursive occurrences of the restored exterior column -/

@[expose] public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

variable {D : KernelChart} {r m : ℕ}

/-- The site and ordered requests determine the carrier of a child of a
complete Wick label. A selected child uses no additional local site tag. -/
noncomputable abbrev childRequestTable {q n j : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 2)) (q + q + n)}
    {e : SourceWord} (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 2)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 2)) :
    Option ℕ × List Item5ChildRequest :=
  let selected : Bool := match addr.2.2.2.2 with
    | .inl k => decide (i = k)
    | .inr _ => false
  (if j ≠ 0 ∧ subword e addr.1 i = [] ∧ selected = false then some j else none,
    addr.childRequests (D := D) H H' Γ Γ' mask l x i)

/-- The site and ordered requests at one child of the actual branch probe. -/
noncomputable abbrev rootedRequest (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    Option ℕ × List Item5ChildRequest :=
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let a := item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  childRequestTable (D := D) (j := j) a (fun k => X.history k.val) (fun k => Y.history k.val)
    (X.source j) (Y.source j) d.mask l y i

/-- Translation preserves the request index and moves the slot of each
recursive request on the restored branch. -/
theorem rootedRequest_translated (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    List.Forall₂ (Item5ChildRequest.Translated u)
      (rootedRequest X Y j d pivot v 0 i).2 (rootedRequest X Y j d pivot v u i).2 := by
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 0).symm v.2.2.2.2
  let a := item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  have h := a.childRequests_translateWord (D := D) u (fun k : Fin (j + 1) => X.history k.val)
    (fun k => Y.history k.val) (X.source j) (Y.source j) d.mask l y i
  have e := item5_rootedBranch_requestTable_restore (D := D) pivot v.2.1 u
    v.2.2.2.2.1 v.2.2.2.2.2 v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
    (fun k : Fin (j + 1) => X.history k.val) (fun k => Y.history k.val)
    (X.source j) (Y.source j) d.mask i
  exact (congrArg (fun R : Option ℕ × List Item5ChildRequest =>
    List.Forall₂ (Item5ChildRequest.Translated u) (rootedRequest X Y j d pivot v 0 i).2 R.2) e).mp h

/-- The child occurrence transport on the restored ordered request lists. -/
noncomputable def rootedRequestEquiv (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    let A := Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)
    let R₀ := rootedRequest X Y j d pivot v 0 i
    let R := rootedRequest X Y j d pivot v u i
    (A R₀.1 R₀.2).Ix ≃ (A R.1 R.2).Ix :=
  Item5ChildRequest.translateAddressList (X.translateRemainder u j) (Y.translateRemainder u j)
    (X.translateRemainderChange Y u j) _ _ (rootedRequest_translated X Y j d pivot v u i)

private theorem addressChildren_Ix_eq_requestTable {q n j : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 2)) (q + q + n)} {e : SourceWord}
    (v : Item5CenteredAddress a e) (H K : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 2)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) :
    (v.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).Ix =
      ((i : Fin (r + 2)) → let R := childRequestTable (D := D) v H K Γ Γ' mask l x i
                           (Item5ChildRequest.addressList old new marked R.1 R.2).Ix) := by
  simp only [Item5CenteredAddress.addressChildren, Item5AddressFamily.withWickLinks,
    Item5AddressFamily.scale, Item5AddressFamily.product]
  apply congrArg (fun B : Fin (r + 2) → Type => (i : Fin (r + 2)) → B i)
  funext i
  have sameSite (P : Prop) (d d' : Decidable P) :
      @ite (Option ℕ) P d (some j) none = @ite (Option ℕ) P d' (some j) none :=
    congrArg (fun inst => @ite (Option ℕ) P inst (some j) none) (Subsingleton.elim d d')
  congr 2
  generalize v.2.2.2.2 = mark
  cases mark <;> exact sameSite _ _ _

/-- Address tuples of the actual branch probe are products over the
restored request lists at each child. -/
theorem childFamily_Ix_eq_rootedRequest (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) :
    let a := (rootedEquiv (u := u) pivot).symm v
    let A := Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)
    (childFamily X Y j d a).Ix =
      ((i : Fin (r + 2)) → let R := rootedRequest X Y j d pivot v u i; (A R.1 R.2).Ix) := by
  intro a A
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let c := item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  have h := addressChildren_Ix_eq_requestTable (D := D) c (fun k : Fin (j + 1) => X.history k.val)
    (fun k => Y.history k.val) (X.source j) (Y.source j) d.mask (X.paired j).value
    (Y.paired j).value l y (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)
  change (Item5PrimitivePrefix.fieldMarksChildren X Y j (X.addressRemainder j)
    (Y.addressRemainder j) (X.addressRemainderChange Y j) a.probeSlot
    (fieldAddress d a)).Ix = _
  simp only [Item5PrimitivePrefix.fieldMarksChildren, fieldAddress, a, rootedEquiv,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
    Equiv.sigmaCongrRight_symm, probeSlot, Item5FieldColor.datum]
  exact h

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
