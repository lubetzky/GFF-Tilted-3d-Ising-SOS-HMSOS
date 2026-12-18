-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthLocalRecenter
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySibling

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthSelectedEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptySibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrence

/-! # The actual empty selected child at a chronological birth -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest Item5RemainderSlot

private theorem selectedTable_trimOccurrenceMass_congr
    {old new marked : Item5RemainderSlot → Item5AddressFamily} {u : Pt}
    (ho : Item5SlotTransport old u) (hn : Item5SlotTransport new u)
    (hm : Item5SlotTransport marked u)
    {p p' : Option ℕ × List Item5ChildRequest}
    (h : List.Forall₂ (Translated u) p.2 p'.2)
    {s s' : Item5RemainderSlot} (hs : s.translateSources u = s')
    {L R M L' R' M' : ℂ}
    (hp : p = (none, [.localTerm L, .oldRemainder s R, .markedRemainder s M]))
    (hp' : p' = (none, [.localTerm L', .oldRemainder s' R', .markedRemainder s' M']))
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (hL : ‖L'‖ₑ = ‖L‖ₑ) (hR : R' = R)
    (hOld : ∀ i : (old s).Ix,
      trimOccurrenceMass (old (s.translateSources u)) F w 1 (ho s i) =
        trimOccurrenceMass (old s) F w 1 i)
    (hZ : ∀ i : (marked s).Ix, (marked s).coefficient i = 0)
    (hZ' : ∀ i : (marked s').Ix, (marked s').coefficient i = 0) :
    ∀ i : (addressList old new marked p.1 p.2).Ix,
      trimOccurrenceMass (addressList old new marked p'.1 p'.2) F w 1
        (translateAddressList ho hn hm p.1 p'.1 h i) =
        trimOccurrenceMass (addressList old new marked p.1 p.2) F w 1 i := by
  subst s' p p' R'
  let A (i : Fin 3) := addressFamily old new marked none
    (([.localTerm L, .oldRemainder s R, .markedRemainder s M] : List Item5ChildRequest).get i)
  let B (i : Fin 3) := addressFamily old new marked none
    (([.localTerm L', .oldRemainder (s.translateSources u) R,
      .markedRemainder (s.translateSources u) M'] : List Item5ChildRequest).get i)
  let move : (Σ k, (A k).Ix) ≃ (Σ k, (B k).Ix) :=
    translateAddressList ho hn hm none none h
  change ∀ i : Σ k, (A k).Ix,
    trimOccurrenceMass (.bind (fun _ => Finset.univ) B) F w 1 (move i) =
      trimOccurrenceMass (.bind (fun _ => Finset.univ) A) F w 1 i
  have he := translate_selectedTable ho hn hm h rfl rfl rfl
  change move ⟨0, ()⟩ = ⟨0, ()⟩ ∧
    (∀ i : (old s).Ix, ∀ i' : (old (s.translateSources u)).Ix, HEq (ho s i) i' →
      move ⟨1, i⟩ = ⟨1, i'⟩) ∧
    (∀ i : (marked s).Ix, ∃ i' : (marked (s.translateSources u)).Ix,
      move ⟨2, i⟩ = ⟨2, i'⟩) at he
  intro i
  rw [Item5CenteredAddress.bindUniv_occurrenceMass B F w 1 (move i),
    Item5CenteredAddress.bindUniv_occurrenceMass A F w 1 i]
  suffices hmass : ∀ (idx : Fin 3) (k : (A idx).Ix),
      trimOccurrenceMass (B (move ⟨idx, k⟩).1) F w 1 (move ⟨idx, k⟩).2 =
        trimOccurrenceMass (A idx) F w 1 k by
    exact hmass i.1 i.2
  intro idx
  fin_cases idx
  · change ∀ k : Unit, trimOccurrenceMass (B (move ⟨0, k⟩).1) F w 1 (move ⟨0, k⟩).2 =
      trimOccurrenceMass (.single L) F w 1 k
    rintro ⟨⟩
    rw [he.1]
    change trimOccurrenceMass (.single L') F w 1 () = trimOccurrenceMass (.single L) F w 1 ()
    have h₁ : () ∈ (Item5AddressFamily.single L').select F := Finset.mem_univ ()
    have h₀ : () ∈ (Item5AddressFamily.single L).select F := Finset.mem_univ ()
    have hm₁ := Item5CenteredAddress.occurrenceMass_selected (.single L') F w 1 () h₁
    have hm₀ := Item5CenteredAddress.occurrenceMass_selected (.single L) F w 1 () h₀
    exact hm₁.trans ((congrArg (fun z => 1 * (z * w [] [] [])) hL).trans hm₀.symm)
  · change ∀ k : (old s).Ix, trimOccurrenceMass (B (move ⟨1, k⟩).1) F w 1 (move ⟨1, k⟩).2 =
      trimOccurrenceMass ((old s).scale R) F w 1 k
    intro k
    rw [he.2.1 k (ho s k) HEq.rfl]
    change trimOccurrenceMass ((old (s.translateSources u)).scale R) F w 1 (ho s k) = _
    rw [Item5CenteredAddress.scale_occurrenceMass (old (s.translateSources u)) R F w 1 (ho s k),
      Item5CenteredAddress.scale_occurrenceMass (old s) R F w 1 k, hOld k]
  · change ∀ k : (marked s).Ix, trimOccurrenceMass (B (move ⟨2, k⟩).1) F w 1 (move ⟨2, k⟩).2 =
      trimOccurrenceMass ((marked s).scale M) F w 1 k
    intro k
    obtain ⟨k', hk'⟩ := he.2.2 k
    rw [hk']
    change trimOccurrenceMass ((marked (s.translateSources u)).scale M') F w 1 k' = _
    rw [Item5CenteredAddress.scale_occurrenceMass (marked (s.translateSources u)) M' F w 1 k',
      Item5CenteredAddress.scale_occurrenceMass (marked s) M F w 1 k]
    simp only [trimOccurrenceMass, hZ, hZ', enorm_zero, zero_mul, ite_self, mul_zero]

private theorem rootedSiblingLocal_sub_enorm_eq_zeroAnchor_of_empty
    {D : KernelChart} {r m j : ℕ} (X Y : Item5PrimitivePrefix D)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hi : item5AllocationSlots v.2.1 k = []) (u : Pt) :
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let L t := rootedSiblingLocal D K (Y.source j) d pivot v k t -
      rootedSiblingLocal D H (X.source j) d pivot v k t
    ‖L u‖ₑ = ‖L 0‖ₑ := by
  intro H K L
  let p t := (item5PinnedBranchEquiv d.family pivot v.2.1 t).symm v.2.2.2.2
  have hword t : (rootedChildSlot d pivot v k t).word = [] := by
    change ((item5AllocationSlots v.2.1 k).map (v.2.2.2.2.1 k).2).map _ = []
    rw [hi, List.map_nil, List.map_nil]
  let c := v.2.2.2.1.1 k
  let value (J : Hist j) Γ t := (item5CenteredChild d.family d.mask
    ((Item5CenteredState.localState D).component J Γ [] c) k (p t).1).2
  have hL t : L t = value K (Y.source j) t - value H (X.source j) t := by
    unfold L rootedSiblingLocal Item5CenteredState.childPart
    rw [hword t]
  have hp : (p u).1 = fun h => (((p 0).1 h).1, ((p 0).1 h).2 + u) :=
    funext (item5PinnedBranchEquiv_symm_translate d.family pivot v.2.1 v.2.2.2.2.1 v.2.2.2.2.2 u).1
  rw [hL u, hL 0]
  unfold value
  rw [hp]
  exact item5_ordinaryLocalChild_sub_enorm_translate d.family d.mask H K (X.source j) (Y.source j)
    c k (p 0).1 u

private theorem emptyBirthSelected_trimOccurrenceMass_eq_zeroAnchor
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hi : item5AllocationSlots v.2.1 k = [])
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) (u : Pt) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    ∀ a, trimOccurrenceMass (rootedRequestFamily X Y j d pivot v u k) F w 1
      (rootedRequestEquiv X Y j d pivot v u k a) =
      trimOccurrenceMass (rootedRequestFamily X Y j d pivot v 0 k) F w 1 a := by
  intro X Y w
  let X₀ := X.addressRemainder j
  let Y₀ := Y.addressRemainder j
  let Z := X.addressRemainderChange Y j
  let H : Hist j := fun i => X.history i.val
  let K : Hist j := fun i => Y.history i.val
  let s := rootedChildSlot d pivot v k
  let L t := rootedSiblingLocal D K (Y.source j) d pivot v k t -
    rootedSiblingLocal D H (X.source j) d pivot v k t
  let N := rootedSiblingFactor K d pivot v k
  let C t := N t - rootedSiblingFactor H d pivot v k t
  let R t := rootedRequest X Y j d pivot v t k
  let T t : List Item5ChildRequest := [.localTerm (L t), .oldRemainder (s t) (C t),
    .markedRemainder (s t) (N t)]
  have hR t : R t = (none, T t) := rootedRequest_eq_birthChild X Y j d pivot v t k hk
  have hs t : (s t).word = [] := by
    change ((item5AllocationSlots v.2.1 k).map (v.2.2.2.2.1 k).2).map _ = []
    rw [hi, List.map_nil, List.map_nil]
  have hslot : (s 0).translateSources u = s u :=
    item5RootedBranchChildRequest_restore d.family pivot v.2.1 v.2.2.2.2.1 v.2.2.2.2.2 k u
  have hlocal := rootedSiblingLocal_sub_enorm_eq_zeroAnchor_of_empty (j := j) X Y d pivot v k hi u
  have hratio : C u = C 0 := congrArg₂ (· - ·)
    (rootedSiblingFactor_eq_zeroAnchor K d pivot v k u)
    (rootedSiblingFactor_eq_zeroAnchor H d pivot v k u)
  have hOld (b : (X₀ (s 0)).Ix) :
      trimOccurrenceMass (X₀ ((s 0).translateSources u)) F w 1 (X.translateRemainder u j (s 0) b) =
        trimOccurrenceMass (X₀ (s 0)) F w 1 b :=
    siblingSlotTransport_empty_mass X Y j false (hs 0) u F τ keep 1 b
  have hz t (b : (Z (s t)).Ix) : (Z (s t)).coefficient b = 0 :=
    P.coefficient_addressRemainderChange_eq_zero_at_birth Q j (s t) b
  have hmove := rootedRequest_translated X Y j d pivot v u k
  have heq := selectedTable_trimOccurrenceMass_congr (X.translateRemainder u j) (Y.translateRemainder u j)
    (X.translateRemainderChange Y u j) hmove hslot (hR 0) (hR u) F w
    hlocal hratio hOld (hz 0) (hz u)
  simpa only [rootedRequestEquiv] using heq

/-- Recenter the original empty selected request, retaining its
signed local difference and the old-side ratio occurrence. -/
theorem rootedRequestMass_emptyBirthSelected_eq_zeroAnchor
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hi : item5AllocationSlots v.2.1 k = [])
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) (u : Pt) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    ∀ a, rootedRequestMass X Y j d pivot v F κ τ k keep u a =
      rootedRequestMass X Y j d pivot v F κ τ k keep 0 a := by
  intro X Y a
  apply rootedRequestMass_eq_zeroAnchor_of_empty X Y j d pivot v k hi F κ τ keep u a
  exact (emptyBirthSelected_trimOccurrenceMass_eq_zeroAnchor P Q j d pivot v k
    hk hi F τ keep u a).trans
    (emptyBirthSelected_trimOccurrenceMass_eq_zeroAnchor P Q j d pivot v k
      hk hi F τ keep 0 a).symm

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
