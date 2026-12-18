-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchTupleTransport

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchTupleTransport

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRootedRequests
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCenteredTransport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchChildRestore

/-! # Translate the original untouched tuple by its rooted requests -/

public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

variable {D : KernelChart} {r m : ℕ}

open Item5BranchPlacementLabel (rootedChildSlot rootedSiblingLocal rootedSiblingFactor placement_fields)

private noncomputable def centeredRequestTable {arity q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (arity + 1)) (q + q + n)} {e : SourceWord}
    (X : Item5PrimitivePrefix D) (j : ℕ)
    (addr : Item5CenteredUnmarkedAddress a e)
    (mask : (i : Fin (arity + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (arity + 1)) :
    Option ℕ × List Item5ChildRequest :=
  (if j ≠ 0 ∧ subword e addr.1 i = [] then some j else none,
    addr.childRequests (D := D) (fun k : Fin (j + 1) => X.history k.val) (X.source j)
      mask l x i)

private theorem probeRequestTable_translate (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (a : Item5UnmarkedFieldAddress p.degree p.word)
    (u : Pt) (i : Fin (a.1.siblings + 1)) :
    probeRequestTable X j (p.translateSources u) (translateFieldAddress u a) i =
      centeredRequestTable X j (a.2.translateWord u) a.1.datum.mask
        (fun k => p.legs (Fin.cast a.1.external_eq k))
        (fun k => p.positions (Fin.cast a.1.external_eq k) + u) i := by
  rcases p with ⟨word, n, legs, positions⟩
  rcases a with ⟨col, addr⟩
  rfl

private theorem translatedCenteredRequestTable_eq_rooted (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v
    let a := p.fieldAddress d
    let slot := p.geometry.probeSlot
    centeredRequestTable X j (a.2.translateWord u) d.mask slot.legs
      (fun k => slot.positions k + u) i = rootedRequestTable X j d pivot v u i := by
  intro p a slot
  let l : Fin d.external → JetLeg := slot.legs
  let x : Fin d.external → Pt := slot.positions
  let addr := a.2
  let A := addr.translateWord u
  let q₀ := (item5PinnedBranchEquiv d.family pivot v.2.1 0).symm v.2.2.2.2
  let q := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let H : Hist j := fun k => X.history k.val
  let s := A.childSlot l (fun k => x k + u) i
  let S := rootedChildSlot d pivot v.geometry i u
  let z := jetKernelOneStepOccurrences A.2.2.1 l (fun k => x k + u)
  have hs₀ := @childSlot_eq r m d pivot v 0 i
  have hs₁ := addr.childSlot_translateWord u l x i
  have hs₂ := childSlot_translate d pivot v u i
  have hs : s = S := hs₁.trans ((congrArg (fun Q : Item5RemainderSlot => Q.translateSources u) hs₀).trans hs₂.symm)
  have hw := congrArg Item5RemainderSlot.word hs
  have hn := congrArg Item5RemainderSlot.degree hs
  have hlegs : s.legs = S.legs := eq_of_heq (slotLegs_heq hs)
  have hz₁ : z = item5TranslateCenters (d.pairs + d.pairs + d.external) u
      (jetKernelOneStepOccurrences addr.2.2.1 l x) :=
    item5_occurrences_translate addr.2.2.1 l x u
  have hz₀ : jetKernelOneStepOccurrences addr.2.2.1 l x = q₀.1 :=
    @placement_fields d.pairs d.external m 0 q₀
  have hz₂ : item5TranslateCenters (d.pairs + d.pairs + d.external) u q₀.1 = q.1 :=
    (funext (item5PinnedBranchEquiv_symm_translate d.family pivot v.2.1
      v.2.2.2.2.1 v.2.2.2.2.2 u).1).symm
  have hz : z = q.1 := hz₁.trans ((congrArg (item5TranslateCenters _ u) hz₀).trans hz₂)
  let c := v.2.2.2.1 i
  let L (e : SourceWord) (pos : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) :=
    (Item5CenteredState.localState D).childPart H (X.source j) e c d.family d.mask i pos (.inr ())
  let R (l : Fin (d.family.words i).length → JetLeg) (n : ℕ) :=
    if c = .regular ∧ d.mask i l then (1 + KernelChart.z H)⁻¹ ^ (n / 2) else 0
  let requests (p : Item5RemainderSlot) (l ζ : ℂ) :=
    (if j ≠ 0 ∧ p.word = [] then some j else none,
      [Item5ChildRequest.localTerm l, .oldRemainder p ζ])
  change requests s (L s.word z) (R s.legs s.degree) =
    requests S (L S.word q.1) (R S.legs S.degree)
  have hL := congrArg₂ L hw hz
  have hR := congrArg₂ R hlegs hn
  have hpair : (L s.word z, R s.legs s.degree) = (L S.word q.1, R S.legs S.degree) :=
    Prod.ext hL hR
  exact congrArg₂ (fun p (pair : ℂ × ℂ) => requests p pair.1 pair.2) hs hpair

private theorem translatedProbeRequestTable_eq_rooted (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v
    let a := p.fieldAddress d
    probeRequestTable X j (p.geometry.probeSlot.translateSources u) (translateFieldAddress u a) i =
      rootedRequestTable X j d pivot v u i := by
  intro p a
  have hprobe := @probeRequestTable_translate D X j p.geometry.probeSlot a u i
  have hroot := @translatedCenteredRequestTable_eq_rooted D r m X j d pivot v u i
  exact hprobe.trans hroot

private theorem moveChildren_of_tables (X : Item5PrimitivePrefix D) (j : ℕ) (u : Pt)
    (s : Item5RemainderSlot) (a : Item5UnmarkedFieldAddress s.degree s.word)
    (A B : Fin (a.1.siblings + 1) → Option ℕ × List Item5ChildRequest)
    (hA : ∀ k, probeRequestTable X j s a k = A k)
    (hB : ∀ k, probeRequestTable X j (s.translateSources u) (translateFieldAddress u a) k = B k)
    (h : ∀ k, List.Forall₂ (Item5ChildRequest.Translated u) (A k).2 (B k).2)
    (i : (X.untouchedChildren j s a).Ix)
    (hi : (X.untouchedChildren j s a).Ix =
      ((k : Fin (a.1.siblings + 1)) → (Item5ChildRequest.addressList (X.addressRemainder j)
        (fun _ => .single 0) (fun _ => .single 0) (A k).1 (A k).2).Ix)) :
    HEq (moveChildren X j u s a i)
      (Equiv.piCongrRight (fun k => Item5ChildRequest.translateAddressList
        (X.translateRemainder u j) (fun _ => Equiv.refl Unit) (fun _ => Equiv.refl Unit)
        (A k).1 (B k).1 (h k)) (cast hi i)) := by
  let H : Hist j := fun k => X.history k.val
  let l := fun k => s.legs (Fin.cast a.1.external_eq k)
  let x := fun k => s.positions (Fin.cast a.1.external_eq k)
  let ho := X.translateRemainder u j
  let hn : Item5SlotTransport (fun _ => Item5AddressFamily.single 0) u := fun _ => Equiv.refl Unit
  let oldTable := probeRequestTable X j s a
  let newTable := probeRequestTable X j (s.translateSources u) (translateFieldAddress u a)
  have hform := a.2.childRequests_translateWord (D := D) u H (X.source j) a.1.datum.mask l x
  unfold moveChildren Item5CenteredUnmarkedAddress.translateChildAddresses
  exact @Item5BranchPlacementLabel.mapLists_cast_congr (Fin (a.1.siblings + 1))
    (X.addressRemainder j) (fun _ => .single 0) (fun _ => .single 0) u ho hn hn
    (Prod.fst ∘ oldTable) (Prod.fst ∘ newTable) (Prod.snd ∘ oldTable) (Prod.snd ∘ newTable)
    A B (funext hA) (funext hB) hform h i hi

private theorem moveChildren_heq_rootedRequests (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v
    ∀ i : (p.children X j d).Ix,
      let i₀ := cast (children_Ix_eq_rootedRequests X j d pivot v 0) i
      HEq (moveChildren X j u p.geometry.probeSlot (p.fieldAddress d) i)
        (fun k => rootedRequestEquiv X j d pivot v u k (i₀ k)) := by
  intro p i i₀
  let s := p.geometry.probeSlot
  let a := p.fieldAddress d
  have hA := @probeRequestTable_eq_rooted D r m X j d pivot v 0
  have hB := @translatedProbeRequestTable_eq_rooted D r m X j d pivot v u
  have hroot := rootedRequest_translated X j d pivot v u
  have hstep := moveChildren_of_tables X j u s a (rootedRequestTable X j d pivot v 0)
    (rootedRequestTable X j d pivot v u) hA hB hroot
  have hIx := children_Ix_eq_rootedRequests X j d pivot v 0
  have htuple := hstep i hIx
  unfold rootedRequestEquiv
  exact htuple

/-- Transporting the original untouched column and restoring the
independent rooted requests give the same tuple. -/
theorem restoreChildren_heq_rootedRequests (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v
    ∀ i : (p.children X j d).Ix,
      let i₀ := cast (children_Ix_eq_rootedRequests X j d pivot v 0) i
      HEq (restoreChildren X j d pivot v u i)
        (fun k => rootedRequestEquiv X j d pivot v u k (i₀ k)) := by
  intro p i i₀
  have h := moveChildren_heq_rootedRequests X j d pivot v u i
  unfold restoreChildren
  rw [Equiv.trans_apply, Equiv.cast_apply]
  exact (cast_heq _ _).trans h

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
