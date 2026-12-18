-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProbeSlot
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeWickProbe

/-! # Restore the ratio request of an exterior unary column -/

@[expose] public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredAddress

open Item5ChildRequest

/-- The three ordered requests of a selected unary child. -/
abbrev unarySelectedRequests (s : Item5RemainderSlot) (L R M : ℂ) : List Item5ChildRequest :=
  [.localTerm L, .oldRemainder s R, .markedRemainder s M]

/-- The selected unary child keeps all three request positions, including
the old remainder occurrence used by the ratio request. -/
theorem exists_unarySelectedRequests {D : KernelChart} {j q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H K : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (hk : addr.2.2.2.2 = .inl 0) :
    ∃ L R M, addr.childRequests (D := D) H K Γ Γ' mask l x 0 =
      unarySelectedRequests (addr.childSlot l x 0) L R M := by
  simp only [childRequests, hk, ite_true]
  exact ⟨_, _, _, rfl⟩

/-- Identify the actual unary child carrier with its sole request list. -/
noncomputable def unarySelectedChildEquiv {D : KernelChart} {j q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H K : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (hk : addr.2.2.2.2 = .inl 0) {s : Item5RemainderSlot} {L R M : ℂ}
    (h : addr.childRequests (D := D) H K Γ Γ' mask l x 0 = unarySelectedRequests s L R M) :
    (addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).Ix ≃
      (addressList old new marked none (unarySelectedRequests s L R M)).Ix := by
  unfold addressChildren
  dsimp only
  letI finOneUnique : Unique (Fin 1) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  refine (Equiv.piUnique _).trans (Equiv.cast (congrArg Item5AddressFamily.Ix ?_))
  simp only [show (default : Fin 1) = 0 from Subsingleton.elim _ _, hk, decide_true,
    Bool.true_eq_false, and_false, ite_false, h]

end Item5CenteredAddress

namespace Item5PrimitivePrefix

open Item5CenteredAddress Item5RemainderSlot
variable {D : KernelChart}

/-- The field slot at the parent query after applying its exterior permutation. -/
noncomputable abbrev ratioLabelSlot {m : ℕ} (k : Item5PositiveUnaryLabel m) :
    Item5RemainderSlot :=
  ⟨(k.parent.atAnchor 0).word, k.parent.1 + 2,
    k.parent.2.2 ∘ k.parentPermutation, k.parent.2.1.1 ∘ k.parentPermutation⟩

/-- The selected unary child at this canonical field slot. -/
noncomputable abbrev ratioLabelAddress {m : ℕ} (k : Item5PositiveUnaryLabel m)
    (h : ChannelIx k.color.datum.family) :
    Item5FieldRootAddress (ratioLabelSlot k).degree (ratioLabelSlot k).word :=
  ⟨.inl ⟨k.color, k.degree_eq⟩, sourceUnaryAt h (ratioLabelSlot k).word k.centers⟩

/-- Restore the second request of a canonical unary label. In particular
the original predecessor is an old, untouched remainder occurrence. -/
noncomputable def unaryRatioChild
    (X Y : Item5PrimitivePrefix D) (j : ℕ) {m : ℕ}
    (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
    (i : (X.addressRemainder j (k.predecessor.atAnchor 0)).Ix) :
    fieldMarksChildIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) (ratioLabelSlot k) (ratioLabelAddress k h) := by
  let r := k.parent
  let d := k.color
  let π := k.parentPermutation
  let a := sourceUnaryAt h (r.atAnchor 0).word k.centers
  let l := r.2.2 ∘ π ∘ Fin.cast k.degree_eq
  let x := r.2.1.1 ∘ π ∘ Fin.cast k.degree_eq
  let H : Hist j := fun t => X.history t.val
  let K : Hist j := fun t => Y.history t.val
  let s := a.childSlot l x 0
  have hs : k.predecessor.atAnchor 0 = s :=
    r.unaryInput_atAnchor_zero d k.degree_eq π h k.centers
  let hk : a.2.2.2.2 = .inl 0 := rfl
  let hex := a.exists_unarySelectedRequests (D := D) H K (X.source j) (Y.source j) d.datum.mask l x hk
  let hi := Equiv.cast (congrArg (fun p => (X.addressRemainder j p).Ix) hs) i
  let E := a.unarySelectedChildEquiv (D := D) H K (X.source j) (Y.source j) d.datum.mask
    (X.paired j).value (Y.paired j).value l x (X.addressRemainder j) (Y.addressRemainder j)
    (X.addressRemainderChange Y j) hk hex.choose_spec.choose_spec.choose_spec
  exact E.symm ⟨1, hi⟩

/-- The original relative row of the second request at a canonical label. -/
noncomputable def unaryRatioOriginal
    (X Y : Item5PrimitivePrefix D) (j : ℕ) {m : ℕ}
    (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
    (i : (X.addressRemainder j (k.predecessor.atAnchor 0)).Ix) :
    Σ r : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j true (r.atAnchor 0)).Ix :=
  let I := fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
    (X.addressRemainderChange Y j)
  let hs := k.parent.exteriorProbe_atAnchor_zero_slot D k.parentPermutation
  let v : I (ratioLabelSlot k) := ⟨ratioLabelAddress k h, X.unaryRatioChild Y j k h i⟩
  ⟨k.parent, ⟨k.parentPermutation, Equiv.cast (congrArg I hs.symm) v⟩⟩

/-- Recover an original relative occurrence from an exterior column
when that column has a canonical label and a unary channel. This map
is independent of the cutoff, tag predicate and absolute anchor. -/
noncomputable def unaryRatioCutoffMap
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) :
    Item5PositiveUnaryExteriorIndex m (X.addressRemainder j) → Option (Σ r : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j true (r.atAnchor 0)).Ix) :=
  fun c => (Function.partialInv
    (fun ki : Σ k : Item5PositiveUnaryLabel m, (X.addressRemainder j (k.predecessor.atAnchor 0)).Ix =>
      ki.1.column ki.2) c).bind fun ⟨k, i⟩ =>
    if h : Nonempty (ChannelIx k.color.datum.family) then
      some (X.unaryRatioOriginal Y j k h.some i)
    else none

/-- Each restored column maps to its original row, including the exterior
permutation and the old predecessor label at the second request. -/
theorem unaryRatioCutoffMap_column
    (X Y : Item5PrimitivePrefix D) (j : ℕ) {m : ℕ}
    (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
    (i : (X.addressRemainder j (k.predecessor.atAnchor 0)).Ix) :
    X.unaryRatioCutoffMap Y j m (k.column i) =
      some (X.unaryRatioOriginal Y j k h i) := by
  unfold unaryRatioCutoffMap
  rw [show k.column i = (fun ki : Σ k : Item5PositiveUnaryLabel m,
      (X.addressRemainder j (k.predecessor.atAnchor 0)).Ix => ki.1.column ki.2) ⟨k, i⟩ from rfl,
    Function.partialInv_left Item5PositiveUnaryLabel.column_injective]
  have hh : Nonempty (ChannelIx k.color.datum.family) := ⟨h⟩
  have he : hh.some = h := (unaryChannel_subsingleton _).allEq _ _
  simp only [Option.bind_some, dite_eq_left hh, he]

private theorem ratioLabel_address_heq (p q : Item5RemainderSlot) (hp : p = q)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = p.degree)
    (hd' : d.datum.external = q.degree) (c : ChannelIx d.datum.family)
    (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt) :
    HEq (⟨.inl ⟨d, hd⟩, sourceUnaryAt c p.word z⟩ : Item5FieldRootAddress p.degree p.word)
      (⟨.inl ⟨d, hd'⟩, sourceUnaryAt c q.word z⟩ : Item5FieldRootAddress q.degree q.word) := by
  subst q
  rfl

private theorem castRatioProbe_fst {I : (s : Item5RemainderSlot) →
    Item5FieldRootAddress s.degree s.word → Type} {p q : Item5RemainderSlot} (he : p = q)
    (v : Sigma (I p)) :
    HEq (Equiv.cast (congrArg (fun s => Sigma (I s)) he) v).1 v.1 := by
  subst q
  rfl

private theorem repackRatioProbe {I : Type} {B : I → Type} (v : Sigma B) (p : I)
    (h : v.1 = p) : (⟨p, cast (congrArg B h) v.2⟩ : Sigma B) = v := by
  subst p
  cases v
  rfl

private theorem castRatioProbe_back {I : Item5RemainderSlot → Type} {p q : Item5RemainderSlot}
    (h h' : p = q) (v : I p) :
    Equiv.cast (congrArg I h'.symm) (Equiv.cast (congrArg I h) v) = v := by
  subst q
  rfl

/-- A selected child mark on the original positive unary cutoff has a
canonical exterior label and an index in the original child product. -/
theorem exists_unaryRatioLabel_of_selected
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff) (r : Item5RelativeSourceSlot m)
    (π : Equiv.Perm (Fin (r.1 + 2)))
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) ((r.atAnchor 0).exteriorProbe D π).slot)
    (hv : v.1 ∈ (Item5FieldRootAddress.window D j (F.1.lattice j)
      ((r.atAnchor 0).exteriorProbe D π).slot.positions).filter
      (fun i => decide (i.1.siblings = 0) = true))
    (hm : ∃ k, v.1.2.2.2.2.2 = .inl k) :
    let I := fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)
    ∃ (label : Item5PositiveUnaryLabel m) (c : ChannelIx label.color.datum.family)
      (i : fieldMarksChildIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) (ratioLabelSlot label) (ratioLabelAddress label c)),
      (⟨label.parent, ⟨label.parentPermutation, Equiv.cast
        (congrArg I (label.parent.exteriorProbe_atAnchor_zero_slot D label.parentPermutation).symm)
        ⟨ratioLabelAddress label c, i⟩⟩⟩ :
          Σ s : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j true (s.atAnchor 0)).Ix) =
        ⟨r, ⟨π, v⟩⟩ := by
  intro I
  let p := ((r.atAnchor 0).exteriorProbe D π).slot
  have hp := r.exteriorProbe_atAnchor_zero_slot D π
  have hpw := congrArg Item5RemainderSlot.word hp
  change p.word = (r.atAnchor 0).word at hpw
  have hpos : p.word ≠ [] := by
    rw [hpw, r.atAnchor_zero]
    exact List.cons_ne_nil _ _
  obtain ⟨d, hd, c, z, ha⟩ := Item5FieldRootAddress.exists_canonicalUnary_of_selected_inherited
    hpos (F.1.lattice j) p.positions v.1 hv hm
  let he : d.datum.external = r.1 + 2 := hd.trans (congrArg Item5RemainderSlot.degree hp)
  let label : Item5PositiveUnaryLabel m :=
    ⟨d, (finCongr he).permCongr.symm π, r, he, z⟩
  have hπ : label.parentPermutation = π := (finCongr he).permCongr.apply_symm_apply π
  let probe (σ : Equiv.Perm (Fin (r.1 + 2))) := ((r.atAnchor 0).exteriorProbe D σ).slot
  let pack (σ : Equiv.Perm (Fin (r.1 + 2))) (i : I (probe σ)) :
      Σ s : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j true (s.atAnchor 0)).Ix :=
    ⟨r, ⟨σ, i⟩⟩
  let p' := ratioLabelSlot label
  have hp' : probe label.parentPermutation = p' :=
    label.parent.exteriorProbe_atAnchor_zero_slot D label.parentPermutation
  have heq : p = p' := (congrArg probe hπ).symm.trans hp'
  let B (a : Item5FieldRootAddress p'.degree p'.word) :=
    fieldMarksChildIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p' a
  let v' : Sigma B := Equiv.cast (congrArg I heq) v
  have hv' : v'.1 = ratioLabelAddress label c := by
    have h₁ := castRatioProbe_fst (I := fun s => fieldMarksChildIx X Y j (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j) s) heq v
    have h₂ := ratioLabel_address_heq p p' heq d hd he c z
    with_reducible exact eq_of_heq (h₁.trans ((heq_of_eq ha).trans h₂))
  have ht (σ : Equiv.Perm (Fin (r.1 + 2))) (hs : probe σ = p')
      (hσ : σ = π) : pack σ (Equiv.cast (congrArg I hs.symm) v') = pack π v := by
    subst σ
    exact congrArg (pack π) (castRatioProbe_back (I := I) heq hs v)
  let i : B (ratioLabelAddress label c) := cast (congrArg B hv') v'.2
  refine ⟨label, c, i, ?_⟩
  have hpair := repackRatioProbe v' (ratioLabelAddress label c) hv'
  have hcast := congrArg (fun i => pack label.parentPermutation
    (Equiv.cast (congrArg I hp'.symm) i)) hpair
  with_reducible exact hcast.trans (ht label.parentPermutation hp' hπ)

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
