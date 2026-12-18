-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestTable
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthPositiveLabels
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchSiblingMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChildCover

/-! # The original cutoff of a chronological sourced sibling -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest
open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart} {r m : ℕ}

/-- Restore an untouched positive-source request across a chronological
birth. Its local entry and recursive slot both come from the side
selected by its position relative to the marked child. -/
private theorem rootedPositiveSibling_equiv_of_birth
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k i : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hik : i ≠ k)
    {o f : ℕ} (ho : (item5AllocationSlots v.2.1 i).length = o + 1)
    (hf : (d.family.words i).length = f + 2) :
    let side := decide (i < k)
    let P := siblingSide (X.addressRemainder j) (Y.addressRemainder j) side
    let T := siblingRelativeTransport X Y j side
    let p := item5BranchChildSourceSlot d.family pivot v.2.1 i ho hf (v.2.2.2.2.1 i)
    let y u := item5BranchChildSourceAnchor v.2.1 i ho (v.2.2.2.2.1 i).2
      (item5BranchAbsolutePivot u v.2.2.2.2.1 v.2.2.2.2.2 i)
    let Z := if i < k then Y else X
    let H : Hist j := fun k => Z.history k.val
    let L := rootedSiblingLocal D H (Z.source j) d pivot v i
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
  intro side P T p y Z H L ζ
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
  have htable (u : Pt) : R u = (none, siblingRequests side (S u) (L u) (ζ u)) := by
    have h := rootedRequest_eq_birthSibling X Y j d pivot v u k i hk hik
    exact h.trans (by rw [ite_eq_right (fun h => hword u h.2)])
  let e u := (Equiv.sumCongr (Equiv.refl Unit) (E u)).trans
    (siblingTableEquiv old new changed none side (S u) (L u) (ζ u) (htable u))
  refine ⟨e 0, ?_⟩
  intro u F w κ b s t a W
  have hs' : (S 0).translateSources u = S u :=
    item5RootedBranchChildRequest_restore d.family pivot v.2.1 v.2.2.2.2.1 v.2.2.2.2.2 i u
  have hm : rootedRequestEquiv X Y j d pivot v u i (e 0 a) = e u a :=
    translateAddressList_siblingTableEquiv (X.translateRemainder u j) (Y.translateRemainder u j)
      (X.translateRemainderChange Y u j) none none side hs' (L 0) (L u) (ζ 0) (ζ u)
      (htable 0) (htable u) (rootedRequest_translated X Y j d pivot v u i)
      (E 0) (E u) (siblingTransport_restore X Y j side d pivot v i ho hf u) a
  rw [hm]
  refine (trimOccurrenceMass_siblingTableEquiv old new changed none side
    (S u) (L u) (ζ u) (htable u) F w W (a.map id (E u))).trans ?_
  cases a with
  | inl => rfl
  | inr a =>
    exact congrArg (‖ζ u‖ₑ * ·) (item5RootedBranchInheritedSourceEquiv_mass_eq d.family pivot
      v.2.1 i ho hf P T u v.2.2.2.2.1 v.2.2.2.2.2 F w κ b s t a)

/-- At a chronological birth, an untouched sourced sibling uses the
relative local and recursive majorants of its chosen side. The
original request occurrences retain their cutoff and tag restriction. -/
theorem rootedRequestMass_positiveBirthSibling_env_of_labelMajorants
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (k i : Fin (r + 2)) (hik : i ≠ k)
    {o f : ℕ} (ho : (item5AllocationSlots owner i).length = o + 1)
    (hf : (d.family.words i).length = f + 2)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b : ℝ) (hb : 0 ≤ b) :
    let side := decide (i < k)
    let P := siblingSide (X.addressRemainder j) (Y.addressRemainder j) side
    let T := siblingRelativeTransport X Y j side
    let s := infraredScale D.shell j
    let Z := if i < k then Y else X
    let H : Hist j := fun k => Z.history k.val
    let slot := item5BranchChildSourceSlot d.family pivot owner i ho hf
    ∀ (L : Item5RelativeSourceSlot o → ENNReal)
      (B : (Σ z : Item5RelativeSourceSlot o, (P (z.atAnchor 0)).Ix) → ENNReal),
      (∀ u (r : Item5RelativeSourceSlot o),
        let p := r.atAnchor u
        r.weight κ b s s u *
          ‖(Item5CenteredState.localState D).prepared H (Z.source j)
            p.word p.degree p.legs p.positions‖ₑ ≤ L r) →
      (∀ u a, item5RelativeOccurrenceRow P (T o) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s u a ≤ B a) →
        ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
          (c : Fin (r + 2) → Item5InputComponent) (_hc : c i = .regular)
          (z : (a : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner a)
          (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
          let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
          let p := slot (z i)
          let e := ENNReal.ofReal (b ^ (f + 2) / (f + 2).factorial *
            s ^ (-engineeringDimension (f + 2) (o + 1)) * s ^ jetWordOrder p.2.2)
          Env (fun u x => e * rootedRequestMass X Y j d pivot v F κ τ i keep u x)
            ((if keep [] then L p else 0) + ‖(1 + KernelChart.z H)⁻¹ ^ ((f + 2) / 2)‖ₑ *
              ∑' x : (P (p.atAnchor 0)).Ix, B ⟨p, x⟩) := by
  classical
  intro side P T s Z H slot L B hL hB
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  intro π h c hc z x v p e
  let J := if keep [] then L p else 0
  have hk : v.2.2.2.1.2 = .inl k := rfl
  let N := ‖(1 + KernelChart.z H)⁻¹ ^ ((f + 2) / 2)‖ₑ
  let major (x : Unit ⊕ (P (p.atAnchor 0)).Ix) :=
    x.elim (fun _ => J) (fun t => N * B ⟨p, t⟩)
  let hanchor (u : Pt) :=
    item5BranchChildSourceAnchor v.2.1 i ho (v.2.2.2.2.1 i).2
      (item5BranchAbsolutePivot u v.2.2.2.2.1 v.2.2.2.2.2 i)
  obtain ⟨E, hE⟩ := rootedPositiveSibling_equiv_of_birth X Y j d pivot v k i
    hk hik ho hf
  refine ⟨major ∘ E.symm, ?_, ?_⟩
  · intro u a
    obtain ⟨a, rfl⟩ := E.surjective a
    have hbound : e * rootedRequestMass X Y j d pivot v F κ τ i keep u (E a) ≤ major a := by
      let Q := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
      let addr := item5BranchAddressAt v.2.1 Q v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
      let l := Prod.fst ∘ Q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
      let y := Prod.snd ∘ Q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
      let S := rootedChildSlot d pivot v i u
      let cov (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) :=
        ENNReal.ofReal (Real.exp (κ * wickSpatialLength
          (item5ChildSites d.family s (Prod.snd ∘ z) (anchor ∘ (List.ofFn Q.2.val).get) addr.1 i)))
      let A := rootedRequestFamily X Y j d pivot v u i
      let x' := rootedRequestEquiv X Y j d pivot v u i (E a)
      have hs : S = p.atAnchor (hanchor u) :=
        (item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u
          v.2.2.2.2.1 v.2.2.2.2.2 i).symm.trans
          (item5PinnedBranchEquiv_symm_inheritedSourceSlot d.family pivot v.2.1 i ho hf u
            v.2.2.2.2.1 v.2.2.2.2.2)
      let eng (Q : Item5RemainderSlot) := ENNReal.ofReal (b ^ Q.degree / Q.degree.factorial *
        s ^ (-engineeringDimension Q.degree Q.word.length) * s ^ jetWordOrder Q.legs)
      have heng : eng S = e := by
        rw [hs]
        have hp : p.1 = f := rfl
        simp only [eng, e, Item5RelativeSourceSlot.atAnchor, List.length_ofFn, hp]
      have hpos : 0 < s := div_pos D.shell.dStar.property (by positivity)
      have hw : p.weight κ b s s (hanchor u) = eng S * cov Q.1 :=
        item5_rootedBranch_positiveChild_weight_eq d.family pivot v.2.1 u
          v.2.2.2.2.1 v.2.2.2.2.2 i ho hf κ b s s hb hpos
      have hfields : jetKernelOneStepOccurrences addr.2.2.1 l y = Q.1 :=
        @placement_fields d.pairs d.external m u Q
      have hmass : rootedRequestMass X Y j d pivot v F κ τ i keep u (E a) =
          cov Q.1 * trimOccurrenceMass A F w 1 x' :=
        congrArg (fun z => cov z * trimOccurrenceMass A F w 1 x') hfields
      have hfactor : trimOccurrenceMass A F w (p.weight κ b s s (hanchor u)) x' =
          p.weight κ b s s (hanchor u) * trimOccurrenceMass A F w 1 x' := by
        unfold trimOccurrenceMass
        split_ifs <;> simp only [one_mul, mul_zero]
      rw [hmass, ← heng, ← mul_assoc, ← hw, ← hfactor, hE u F w κ b s s a]
      cases a with
      | inl =>
        let current := rootedSiblingLocal D H (Z.source j) d pivot v i u
        let prepared (p : Item5RemainderSlot) :=
          (Item5CenteredState.localState D).prepared H (Z.source j) p.word p.degree p.legs p.positions
        have hword : S.word ≠ [] := by
          have hlen : (p.atAnchor (hanchor u)).word.length = o + 1 := List.length_ofFn
          rw [← hs] at hlen
          intro he
          rw [he, List.length_nil] at hlen
          omega
        have hlocal : current = if d.mask i S.legs then prepared S else 0 :=
          rootedSiblingLocal_regular_of_nonempty (D := D) H (Z.source j) d pivot v i u hc hword
        have hcut := Item5CenteredAddress.cutoffMass_localRequest_eq (D := D)
          (fun _ => .single 0) (fun _ => .single 0) (fun _ => .single 0)
          none current F τ keep
        change (Item5AddressFamily.single current).cutoffMass F w =
          (if keep [] then ‖current‖ₑ else 0) at hcut
        change p.weight κ b s s (hanchor u) * (Item5AddressFamily.single current).cutoffMass F w ≤ J
        rw [hcut]
        by_cases hkeep : keep []
        · rw [ite_eq_left hkeep]
          have hnorm : ‖current‖ₑ ≤ ‖prepared S‖ₑ := by
            rw [hlocal]
            split_ifs <;> simp
          have hp : prepared S = prepared (p.atAnchor (hanchor u)) := congrArg prepared hs
          refine (mul_le_mul_right hnorm _).trans ?_
          simpa only [hp, J, hkeep, ite_true] using hL (hanchor u) p
        · simp only [hkeep, ite_false, mul_zero, J, le_refl]
      | inr a =>
        have hz : ‖rootedSiblingFactor H d pivot v i u‖ₑ ≤ N := by
          dsimp only [rootedSiblingFactor]
          split
          · exact (congrArg (fun n : ℕ => ‖(1 + KernelChart.z H)⁻¹ ^ (n / 2)‖ₑ) hf).le
          · rw [enorm_zero]
            exact zero_le
        exact mul_le_mul' hz (hB (hanchor u) ⟨p, a⟩)
    simpa only [Function.comp_apply, E.symm_apply_apply] using hbound
  · rw [← E.tsum_eq (major ∘ E.symm)]
    simp only [Function.comp_apply, E.symm_apply_apply]
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    change (∑' _ : Unit, J) + ∑' x : (P (p.atAnchor 0)).Ix, N * B ⟨p, x⟩ ≤ _
    rw [tsum_fintype, Fintype.sum_unique, ENNReal.tsum_mul_left]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
