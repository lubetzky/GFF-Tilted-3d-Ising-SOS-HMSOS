-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestOccurrence

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffRestore

/-! # Centered branch transport in rooted request coordinates -/

public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

private theorem mapLists_cast_congr {ι : Type} {old new marked : Item5RemainderSlot → Item5AddressFamily}
    {u : Pt} (ho : Item5SlotTransport old u) (hn : Item5SlotTransport new u)
    (hm : Item5SlotTransport marked u)
    (p p' : ι → Option ℕ) (as bs : ι → List Item5ChildRequest)
    (A B : ι → Option ℕ × List Item5ChildRequest)
    (hA : (fun i => (p i, as i)) = A) (hB : (fun i => (p' i, bs i)) = B)
    (h : ∀ i, List.Forall₂ (Item5ChildRequest.Translated u) (as i) (bs i))
    (h' : ∀ i, List.Forall₂ (Item5ChildRequest.Translated u) (A i).2 (B i).2)
    (v : ∀ i, (Item5ChildRequest.addressList old new marked (p i) (as i)).Ix)
    (hv : ((i : ι) → (Item5ChildRequest.addressList old new marked (p i) (as i)).Ix) =
      ((i : ι) → (Item5ChildRequest.addressList old new marked (A i).1 (A i).2).Ix)) :
    HEq (Equiv.piCongrRight (fun i => Item5ChildRequest.translateAddressList
      ho hn hm (p i) (p' i) (h i)) v)
      (Equiv.piCongrRight (fun i => Item5ChildRequest.translateAddressList
      ho hn hm (A i).1 (B i).1 (h' i)) (cast hv v)) := by
  subst A
  subst B
  rfl

private theorem moveAddressChildren_of_tables {D : KernelChart} {r q n j : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 2)) (q + q + n)} {e : SourceWord}
    (v : Item5CenteredAddress a e) (u : Pt) (H K : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 2)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : Item5SlotTransport old u) (hn : Item5SlotTransport new u)
    (hm : Item5SlotTransport marked u)
    (A B : Fin (r + 2) → Option ℕ × List Item5ChildRequest)
    (hA : ∀ i, childRequestTable (D := D) v H K Γ Γ' mask l x i = A i)
    (hB : ∀ i, childRequestTable (D := D) (v.translateWord u) H K Γ Γ' mask l (fun i => x i + u) i = B i)
    (h : ∀ i, List.Forall₂ (Item5ChildRequest.Translated u) (A i).2 (B i).2)
    (w : (v.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).Ix)
    (hw : (v.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).Ix =
      ((i : Fin (r + 2)) → (Item5ChildRequest.addressList old new marked (A i).1 (A i).2).Ix)) :
    HEq (v.translateChildAddresses (D := D) u H K Γ Γ' mask g g' l x ho hn hm w)
      (Equiv.piCongrRight (fun i =>
        Item5ChildRequest.translateAddressList ho hn hm (A i).1 (B i).1 (h i)) (cast hw w)) := by
  have sameSite (P : Prop) (d d' : Decidable P) :
      @ite (Option ℕ) P d (some j) none = @ite (Option ℕ) P d' (some j) none :=
    congrArg (fun inst => @ite (Option ℕ) P inst (some j) none) (Subsingleton.elim d d')
  unfold Item5CenteredAddress.translateChildAddresses
  refine mapLists_cast_congr ho hn hm _ _ _ _ A B ?_ ?_ _ h w hw
  · funext i
    rw [← hA i]
    simp only [childRequestTable]
    congr 1
    generalize v.2.2.2.2 = mark
    cases mark <;> exact sameSite _ _ _
  · funext i
    rw [← hB i]
    simp only [childRequestTable]
    congr 1
    generalize (v.translateWord u).2.2.2.2 = mark
    cases mark <;> exact sameSite _ _ _

private theorem translatedRootedTable {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    let q := (item5PinnedBranchEquiv d.family pivot v.2.1 0).symm v.2.2.2.2
    let c := item5BranchAddressAt v.2.1 q v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
    let l := Prod.fst ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    let y := Prod.snd ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    childRequestTable (D := D) (c.translateWord u)
      (fun k : Fin (j + 1) => X.history k.val) (fun k => Y.history k.val)
      (X.source j) (Y.source j) d.mask l (fun k => y k + u) i =
        rootedRequest X Y j d pivot v u i := by
  intro q c l y
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let b := item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  let l' := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let y' := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let H : Hist j := fun k => X.history k.val
  let K : Hist j := fun k => Y.history k.val
  obtain ⟨hfields, hword⟩ := item5PinnedBranchEquiv_symm_translate d.family pivot v.2.1
    v.2.2.2.2.1 v.2.2.2.2.2 u
  have he := Item5BranchPlacementLabel.probe_word_translate p.2 q.2 hword
  have hb := item5BranchAddressAt_restore (a := d.family) pivot v.2.1
    v.2.2.2.2.1 v.2.2.2.2.2 u v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  have hl : l' = l := by
    funext k
    have h := congrArg (fun x : JetLeg × Pt => x.1) (hfields (Fin.natAdd (d.pairs + d.pairs) k))
    exact h
  have hy : y' = fun k => y k + u := by
    funext k
    have h := congrArg (fun x : JetLeg × Pt => x.2) (hfields (Fin.natAdd (d.pairs + d.pairs) k))
    exact h
  have table_congr {a e : SourceWord} (w : Item5CenteredAddress d.family a)
      (w' : Item5CenteredAddress d.family e) (he : a = e) (hw : HEq w w')
      (l l' : Fin d.external → JetLeg) (hl : l = l')
      (x x' : Fin d.external → Pt) (hx : x = x') :
      childRequestTable (D := D) w H K (X.source j) (Y.source j) d.mask l x i =
        childRequestTable (D := D) w' H K (X.source j) (Y.source j) d.mask l' x' i := by
    subst e
    subst l'
    subst x'
    rw [eq_of_heq hw]
  exact table_congr (c.translateWord u) b he.symm hb.symm l l' hl.symm _ y' hy.symm

/-- Moving the centered branch transports every member of the ordered
recursive request tuple in its own rooted request coordinates. -/
theorem rootedCenteredChildTransport_heq {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) :
    let q := (item5PinnedBranchEquiv d.family pivot v.2.1 0).symm v.2.2.2.2
    let c := item5BranchAddressAt v.2.1 q v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
    let l := Prod.fst ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    let y := Prod.snd ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    let H : Hist j := fun k => X.history k.val
    let K : Hist j := fun k => Y.history k.val
    let old := X.addressRemainder j
    let new := Y.addressRemainder j
    let marked := X.addressRemainderChange Y j
    let ho := X.translateRemainder u j
    let hn := Y.translateRemainder u j
    let hm := X.translateRemainderChange Y u j
    ∀ w : (c.addressChildren (D := D) H K (X.source j) (Y.source j) d.mask
      (X.paired j).value (Y.paired j).value l y old new marked).Ix,
      let w₀ := cast (childFamily_Ix_eq_rootedRequest X Y j d pivot v 0) w
      HEq (c.translateChildAddresses (D := D) u H K (X.source j) (Y.source j) d.mask
          (X.paired j).value (Y.paired j).value l y ho hn hm w)
        (fun i => rootedRequestEquiv X Y j d pivot v u i (w₀ i)) := by
  intro q c l y H K old new marked ho hn hm w w₀
  have ha (i : Fin (r + 2)) :
      childRequestTable (D := D) c H K (X.source j) (Y.source j) d.mask l y i =
        rootedRequest X Y j d pivot v 0 i := rfl
  have hb := translatedRootedTable X Y j d pivot v u
  have hstep := moveAddressChildren_of_tables (D := D) c u H K (X.source j) (Y.source j)
    d.mask (X.paired j).value (Y.paired j).value l y ho hn hm
    (rootedRequest X Y j d pivot v 0) (rootedRequest X Y j d pivot v u)
    ha hb (rootedRequest_translated X Y j d pivot v u)
  have hIx := childFamily_Ix_eq_rootedRequest X Y j d pivot v 0
  have hpart := hstep w
  have htuple := hpart hIx
  unfold rootedRequestEquiv
  exact htuple

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
