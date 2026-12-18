-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCenteredTransport

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCenteredTransport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickChildTransportComp
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickChildProjection

/-! # Transport of actual exterior branches by their rooted request tuples -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

private noncomputable def probeTable {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (a : Item5FieldRootAddress p.degree p.word)
    (i : Fin (a.1.siblings + 1)) : Option ℕ × List Item5ChildRequest :=
  Item5CenteredAddress.requestTable (D := D) a.2 (fun k : Fin (j + 1) => X.history k.val)
    (fun k : Fin (j + 1) => Y.history k.val) (X.source j) (Y.source j) a.1.datum.mask
    (fun k => p.legs (Fin.cast a.1.external_eq k))
    (fun k => p.positions (Fin.cast a.1.external_eq k)) i

private theorem probeTable_congr {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    {p q : Item5RemainderSlot} (hp : p = q) (a : Item5FieldRootAddress p.degree p.word)
    (b : Item5FieldRootAddress q.degree q.word) (h : HEq a b)
    (i : Fin (a.1.siblings + 1)) (k : Fin (b.1.siblings + 1)) (hk : HEq i k) :
    probeTable X Y j p a i = probeTable X Y j q b k := by
  subst q
  obtain rfl : a = b := eq_of_heq h
  rw [eq_of_heq hk]

private theorem moveProbeTable {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (u : Pt) {p q : Item5RemainderSlot} (hp : p.translateSources u = q)
    (a : Item5FieldRootAddress p.degree p.word) (b : Item5FieldRootAddress q.degree q.word)
    (h : HEq (Item5FieldRootAddress.translateEquiv p.word u a) b)
    (i : Fin (a.1.siblings + 1)) (k : Fin (b.1.siblings + 1)) (hk : HEq i k) :
    Item5CenteredAddress.requestTable (D := D) (a.2.translateWord u) (fun l : Fin (j + 1) => X.history l.val)
      (fun l : Fin (j + 1) => Y.history l.val) (X.source j) (Y.source j) a.1.datum.mask
      (fun l => p.legs (Fin.cast a.1.external_eq l))
      (fun l => p.positions (Fin.cast a.1.external_eq l) + u) i =
        probeTable X Y j q b k := by
  rcases a with ⟨c, a⟩
  let z : Item5FieldRootAddress (p.translateSources u).degree (p.translateSources u).word :=
    ⟨c, a.translateWord u⟩
  have hz : HEq z b := h
  exact probeTable_congr X Y j hp z b hz i k hk

private theorem centeredRequestTable_eq {D : KernelChart} {r q n j : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 2)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H K : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 2)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 2)) :
    Item5CenteredAddress.requestTable (D := D) addr H K Γ Γ' mask l x i =
      childRequestTable (D := D) addr H K Γ Γ' mask l x i := by
  unfold Item5CenteredAddress.requestTable childRequestTable
  apply Prod.ext
  · have sameSite (P : Prop) (d d' : Decidable P) :
      @ite (Option ℕ) P d (some j) none = @ite (Option ℕ) P d' (some j) none :=
      congrArg (fun inst => @ite (Option ℕ) P inst (some j) none) (Subsingleton.elim d d')
    generalize addr.2.2.2.2 = mark
    cases mark <;> exact sameSite _ _ _
  · rfl

private theorem rootedProbeTable_eq {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    let a := (rootedEquiv (u := u) pivot).symm v
    probeTable X Y j a.probeSlot (fieldAddress d a) i = rootedRequest X Y j d pivot v u i := by
  intro a
  let q := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let c := item5BranchAddressAt v.2.1 q v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  let l := Prod.fst ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let y := Prod.snd ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let p : Item5RemainderSlot := ⟨List.ofFn q.2.val, d.external, l, y⟩
  let b : Item5FieldRootAddress p.degree p.word := ⟨.inr ⟨r, ⟨d, rfl⟩⟩, c⟩
  have hp : a.probeSlot = p := rfl
  have hb : HEq (fieldAddress d a) b := HEq.rfl
  have hc := probeTable_congr X Y j hp (fieldAddress d a) b hb i i (HEq.rfl : HEq i i)
  have hs : probeTable X Y j p b i = Item5CenteredAddress.requestTable (D := D) c
      (fun k : Fin (j + 1) => X.history k.val) (fun k : Fin (j + 1) => Y.history k.val)
      (X.source j) (Y.source j) d.mask l y i := rfl
  have hd := centeredRequestTable_eq (D := D) c (fun k : Fin (j + 1) => X.history k.val)
    (fun k : Fin (j + 1) => Y.history k.val) (X.source j) (Y.source j) d.mask l y i
  exact hc.trans (hs.trans hd)

private theorem translatedProbeTable_eq_rootedRequest {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    let p := a₀.probeSlot
    let a := fieldAddress d a₀
    childRequestTable (D := D) (a.2.translateWord u)
      (fun k : Fin (j + 1) => X.history k.val) (fun k : Fin (j + 1) => Y.history k.val)
      (X.source j) (Y.source j) a.1.datum.mask
      (fun k => p.legs (Fin.cast a.1.external_eq k))
      (fun k => p.positions (Fin.cast a.1.external_eq k) + u) i =
        rootedRequest X Y j d pivot v u i := by
  intro a₀ p a
  let a' := (rootedEquiv (u := u) pivot).symm v
  let b := fieldAddress d a'
  have hslot : p.translateSources u = a'.probeSlot := (rooted_probeSlot_translate d pivot v u).symm
  have hlabel : HEq (Item5FieldRootAddress.translateEquiv p.word u a) b :=
    (rooted_fieldAddress_restore d pivot v u).symm
  have h := moveProbeTable X Y j u hslot a b hlabel i i (HEq.rfl : HEq i i)
  have hr := rootedProbeTable_eq X Y j d pivot v u i
  have hl := centeredRequestTable_eq (D := D) (a.2.translateWord u)
    (fun k : Fin (j + 1) => X.history k.val) (fun k : Fin (j + 1) => Y.history k.val)
    (X.source j) (Y.source j) a.1.datum.mask (fun k => p.legs (Fin.cast a.1.external_eq k))
    (fun k => p.positions (Fin.cast a.1.external_eq k) + u) i
  exact hl.symm.trans (h.trans hr)

private theorem probeChildTransport_heq {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) :
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    ∀ w : (childFamily X Y j d a₀).Ix,
      let w₀ := cast (childFamily_Ix_eq_rootedRequest X Y j d pivot v 0) w
      let p := a₀.probeSlot
      let ho := X.translateRemainder u j
      let hn := Y.translateRemainder u j
      let hm := X.translateRemainderChange Y u j
      let a := fieldAddress d a₀
      HEq (a.2.translateChildAddresses (D := D) u
        (fun k : Fin (j + 1) => X.history k.val) (fun k : Fin (j + 1) => Y.history k.val)
        (X.source j) (Y.source j) a.1.datum.mask (X.paired j).value (Y.paired j).value
        (fun k => p.legs (Fin.cast a.1.external_eq k))
        (fun k => p.positions (Fin.cast a.1.external_eq k)) ho hn hm w)
        (fun i => rootedRequestEquiv X Y j d pivot v u i (w₀ i)) := by
  intro a₀ w w₀ p ho hn hm a
  let H : Hist j := fun k => X.history k.val
  let K : Hist j := fun k => Y.history k.val
  let l := fun i => p.legs (Fin.cast a.1.external_eq i)
  let y := fun i => p.positions (Fin.cast a.1.external_eq i)
  have ha (i : Fin (r + 2)) :
      childRequestTable (D := D) a.2 H K (X.source j) (Y.source j) a.1.datum.mask l y i =
        rootedRequest X Y j d pivot v 0 i := rfl
  have hb := translatedProbeTable_eq_rootedRequest X Y j d pivot v u
  have hstep := moveAddressChildren_of_tables (D := D) a.2 u H K (X.source j) (Y.source j)
    a.1.datum.mask (X.paired j).value (Y.paired j).value l y ho hn hm
    (rootedRequest X Y j d pivot v 0) (rootedRequest X Y j d pivot v u)
    ha hb (rootedRequest_translated X Y j d pivot v u)
  have hIx := childFamily_Ix_eq_rootedRequest X Y j d pivot v 0
  have htuple := hstep w hIx
  unfold rootedRequestEquiv
  exact htuple

/-- The actual exterior transport agrees with moving each ordered
child request in rooted coordinates. Each child can therefore use its
own relative predecessor majorant on the original cutoff. -/
theorem rootedRequestEquiv_tuple_heq {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) :
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    ∀ w : (childFamily X Y j d a₀).Ix,
      let w₀ := cast (childFamily_Ix_eq_rootedRequest X Y j d pivot v 0) w
      let p := a₀.probeSlot
      let ho := X.translateRemainder u j
      let hn := Y.translateRemainder u j
      let hm := X.translateRemainderChange Y u j
      let f := Item5PrimitivePrefix.translateFieldMarksFiber X Y j u p ho hn hm
        ⟨fieldAddress d a₀, w⟩
      HEq f.2 (fun i => rootedRequestEquiv X Y j d pivot v u i (w₀ i)) := by
  intro a₀ w w₀ p ho hn hm f
  have hleft := Item5PrimitivePrefix.translateFieldMarksFiber_child_heq_at_mk
    X Y j u p ho hn hm (fieldAddress d a₀) w
  have hright := probeChildTransport_heq X Y j d pivot v u w
  with_reducible exact hleft.trans hright

private theorem eq_cast_symm_of_heq {A B : Type} (h : A = B)
    {a : A} {b : B} (e : HEq a b) : a = cast h.symm b := by
  subst B
  exact eq_of_heq e

/-- The original cutoff row evaluates the restored probe on the tuple
obtained by moving each of its ordered requests. The exterior factorial
and the actual cutoff and tag weight are carried through the identity. -/
theorem originalColumn_row_eq_rootedRequest {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) :
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    let a := (rootedEquiv (u := u) pivot).symm v
    ∀ w₀ : (childFamily X Y j d a₀).Ix,
      let w := cast (childFamily_Ix_eq_rootedRequest X Y j d pivot v 0) w₀
      let moved := fun i => rootedRequestEquiv X Y j d pivot v u i (w i)
      let w' := cast (childFamily_Ix_eq_rootedRequest X Y j d pivot v u).symm moved
      ∀ (F : Item5Cutoff)
        (weight : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s t : ℝ),
        item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
          (D.item5PositiveAddressTransport.wick X Y j false m) F weight κ b s t u
          (originalColumn X Y j d a₀ w₀) =
        (d.external.factorial : ENNReal)⁻¹ *
          X.sourceWickProbeMass Y F j false a.probeSlot ⟨fieldAddress d a, w'⟩ weight
            ((parent d a₀).weight κ b s t u) := by
  intro a₀ a w₀ w moved w' F weight κ b s t
  obtain ⟨i, hi, hrow⟩ := originalColumn_row_eq_rooted_restore X Y j d pivot v u w₀
  have hm := rootedRequestEquiv_tuple_heq X Y j d pivot v u w₀
  have ht := hi.symm.trans hm
  have h := eq_cast_symm_of_heq (childFamily_Ix_eq_rootedRequest X Y j d pivot v u) ht
  have hrow' := hrow F weight κ b s t
  exact hrow'.trans (congrArg (fun i : (childFamily X Y j d a).Ix => (d.external.factorial : ENNReal)⁻¹ *
    X.sourceWickProbeMass Y F j false a.probeSlot ⟨fieldAddress d a, i⟩ weight
      ((parent d a₀).weight κ b s t u)) h)

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
