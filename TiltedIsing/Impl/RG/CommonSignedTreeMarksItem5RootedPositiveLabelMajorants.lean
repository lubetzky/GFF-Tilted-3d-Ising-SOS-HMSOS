-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedRequestMask
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedSourceLabelSum

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchSiblingMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchSourceEnvelopes
import Mathlib.Tactic

/-! # Common label majorants of positively allocated inherited children -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest
open Item5RemainderSlot (trimOccurrenceMass)

/-- The untouched sourced sibling uses the same relative local and
recursive majorants in every canonical color. The original request
occurrences retain their cutoff and their tag restriction. -/
theorem rootedRequestMass_positiveSibling_env_of_labelMajorants
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (k i : Fin (r + 2)) (hik : i ≠ k)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    {o f : ℕ} (ho : (item5AllocationSlots owner i).length = o + 1)
    (hf : (d.family.words i).length = f + 2)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b : ℝ) (hb : 0 ≤ b) :
    let side := decide (i < k)
    let P := siblingSide (X.addressRemainder j) (Y.addressRemainder j) side
    let T := siblingRelativeTransport X Y j side
    let s := infraredScale D.shell j
    let H : Hist j := fun k => X.history k.val
    let slot := item5BranchChildSourceSlot d.family pivot owner i ho hf
    ∀ (L : Item5RelativeSourceSlot o → ENNReal)
      (B : (Σ z : Item5RelativeSourceSlot o, (P (z.atAnchor 0)).Ix) → ENNReal),
      (∀ u (r : Item5RelativeSourceSlot o),
        let p := r.atAnchor u
        r.weight κ b s s u *
          ‖(Item5CenteredState.localState D).prepared H (X.source j)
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
  intro side P T s H slot L B hL hB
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
  obtain ⟨E, hE⟩ := rootedPositiveSibling_equiv_of_current X Y j d pivot v k i
    hk hik hh hΓ ho hf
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
        let current := rootedSiblingLocal D H (X.source j) d pivot v i u
        let prepared (p : Item5RemainderSlot) :=
          (Item5CenteredState.localState D).prepared H (X.source j) p.word p.degree p.legs p.positions
        have hword : S.word ≠ [] := by
          have hlen : (p.atAnchor (hanchor u)).word.length = o + 1 := List.length_ofFn
          rw [← hs] at hlen
          intro he
          rw [he, List.length_nil] at hlen
          omega
        have hlocal : current = if d.mask i S.legs then prepared S else 0 := by
          let Q' := item5PinnedBranchChildRequest d.family v.2.1 Q i
          have hQ : Q' = S := item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u
            v.2.2.2.2.1 v.2.2.2.2.2 i
          have hindices {R S : Item5RemainderSlot} (he : R = S) :
              HEq R.legs S.legs ∧ HEq R.positions S.positions := by
            cases he
            exact ⟨HEq.rfl, HEq.rfl⟩
          have hlegs : Q'.legs = S.legs := eq_of_heq (hindices hQ).1
          have hpos : Q'.positions = S.positions := eq_of_heq (hindices hQ).2
          have hc' : v.2.2.2.1.1 i = .regular := hc
          change (Item5CenteredState.localState D).childPart H (X.source j) S.word
            (v.2.2.2.1.1 i) d.family d.mask i Q.1 (.inr ()) = _
          simp only [hc', Item5CenteredState.childPart, Item5CenteredState.component,
            hword, and_false, ite_false, item5CenteredChild]
          change (if d.mask i Q'.legs then (Item5CenteredState.localState D).prepared H
            (X.source j) S.word (d.family.words i).length Q'.legs Q'.positions else 0) = _
          rw [hlegs, hpos]
          rfl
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
