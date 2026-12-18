-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestTable
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchOccurrenceMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrence
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthVanishing
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChildCover
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchSiblingMass
import Mathlib.Tactic

/-! # Original occurrence envelope of the selected branch child at birth -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest Item5RemainderSlot

private theorem translate_selectedTable
    {old new marked : Item5RemainderSlot → Item5AddressFamily} {u : Pt}
    (ho : Item5SlotTransport old u) (hn : Item5SlotTransport new u)
    (hm : Item5SlotTransport marked u)
    {p p' : Option ℕ × List Item5ChildRequest}
    (h : List.Forall₂ (Translated u) p.2 p'.2)
    {s s' : Item5RemainderSlot} (hs : s.translateSources u = s')
    {L R M L' R' M' : ℂ}
    (hp : p = (none, [.localTerm L, .oldRemainder s R, .markedRemainder s M]))
    (hp' : p' = (none, [.localTerm L', .oldRemainder s' R', .markedRemainder s' M'])) :
    let I (p : Option ℕ × List Item5ChildRequest) :=
      (addressList old new marked p.1 p.2).Ix
    let e := Equiv.cast (congrArg I hp)
    let e' := Equiv.cast (congrArg I hp')
    e' (translateAddressList ho hn hm p.1 p'.1 h (e.symm ⟨0, ()⟩)) = ⟨0, ()⟩ ∧
    (∀ i : (old s).Ix, ∀ i' : (old s').Ix, HEq (ho s i) i' →
      e' (translateAddressList ho hn hm p.1 p'.1 h (e.symm ⟨1, i⟩)) = ⟨1, i'⟩) ∧
    (∀ i : (marked s).Ix, ∃ i' : (marked s').Ix,
      e' (translateAddressList ho hn hm p.1 p'.1 h (e.symm ⟨2, i⟩)) = ⟨2, i'⟩) := by
  subst s' p p'
  refine ⟨rfl, ?_, fun i => ⟨hm s i, rfl⟩⟩
  intro i i' hi
  rw [← eq_of_heq hi]
  rfl

private theorem selectedTable_env_of_local_ratio
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (q : Pt → Item5RemainderSlot) (R : Pt → Option ℕ × List Item5ChildRequest)
    (L C M : Pt → ℂ)
    (hR : ∀ u, R u = (none, [.localTerm (L u), .oldRemainder (q u) (C u),
      .markedRemainder (q u) (M u)]))
    (ho : ∀ u, Item5SlotTransport old u) (hn : ∀ u, Item5SlotTransport new u)
    (hm : ∀ u, Item5SlotTransport marked u)
    (hq : ∀ u, (q 0).translateSources u = q u)
    (hmove : ∀ u, List.Forall₂ (Translated u) (R 0).2 (R u).2)
    (hzero : ∀ u i, (marked (q u)).coefficient i = 0)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : Pt → ENNReal)
    {P : Type} (E : ∀ u, P ≃ (old (q u)).Ix)
    (hE : ∀ u i, HEq (ho u (q 0) (E 0 i)) (E u i))
    (B : P → ENNReal) (a c : ENNReal)
    (hL : ∀ u, W u * (addressFamily old new marked none (.localTerm (L u))).cutoffMass F w ≤ a)
    (hC : ∀ u, ‖C u‖ₑ ≤ c)
    (hB : ∀ u i, trimOccurrenceMass (old (q u)) F w (W u) (E u i) ≤ B i) :
    let A u := addressList old new marked (R u).1 (R u).2
    Env (fun u i => trimOccurrenceMass (A u) F w (W u)
      (translateAddressList (ho u) (hn u) (hm u) (R 0).1 (R u).1 (hmove u) i))
      (a + c * ∑' i, B i) := by
  intro A
  let S (u : Pt) : Option ℕ × List Item5ChildRequest := (none, ([.localTerm (L u), .oldRemainder (q u) (C u),
    .markedRemainder (q u) (M u)] : List Item5ChildRequest))
  let I (p : Option ℕ × List Item5ChildRequest) := (addressList old new marked p.1 p.2).Ix
  let V (u : Pt) (k : Fin 3) := (addressFamily old new marked none ((S u).2.get k)).Ix
  let T (u : Pt) : I (R u) ≃ (Σ k, V u k) := Equiv.cast (congrArg I (hR u))
  let major (i : Σ k, V 0 k) : ENNReal :=
    Fin.cases (motive := fun k => V 0 k → ENNReal) (fun _ => a)
      (Fin.cases (motive := fun k => V 0 k.succ → ENNReal)
        (fun i => c * B ((E 0).symm i)) (fun _ _ => 0)) i.1 i.2
  have hsum : (∑' i : Σ k, V 0 k, major i) = a + c * ∑' i, B i := by
    rw [ENNReal.tsum_sigma', tsum_fintype, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    change (∑' _ : Unit, a) + ((∑' i : (old (q 0)).Ix, c * B ((E 0).symm i)) + ∑' _ : (marked (q 0)).Ix, 0) = _
    rw [ENNReal.tsum_mul_left, (E 0).symm.tsum_eq B, tsum_zero, add_zero]
    simp
  refine ⟨fun i => major (T 0 i), ?_, ((T 0).tsum_eq major).trans_le hsum.le⟩
  intro u i
  let moved := translateAddressList (ho u) (hn u) (hm u) (R 0).1 (R u).1 (hmove u)
  have hmass (x : (A u).Ix) := Item5CenteredAddress.occurrenceMass_cast
    (congrArg (fun p => addressList old new marked p.1 p.2) (hR u)) F w (W u) x
  change trimOccurrenceMass (A u) F w (W u) (moved i) ≤ major (T 0 i)
  rw [hmass]
  change trimOccurrenceMass (addressList old new marked none (S u).2) F w (W u)
    (T u (moved i)) ≤ _
  obtain ⟨v, rfl⟩ := (T 0).symm.surjective i
  rw [(T 0).apply_symm_apply v]
  let go (t : Σ k, V 0 k) : Σ k, V u k := T u (moved ((T 0).symm t))
  let mass (k : Σ k, V u k) :=
    trimOccurrenceMass (addressList old new marked none (S u).2) F w (W u) k
  change mass (go v) ≤ major v
  have h := translate_selectedTable (ho u) (hn u) (hm u) (hmove u) (hq u) (hR 0) (hR u)
  change go ⟨0, ()⟩ = ⟨0, ()⟩ ∧
    (∀ i : (old (q 0)).Ix, ∀ i' : (old (q u)).Ix, HEq (ho u (q 0) i) i' →
      go ⟨1, i⟩ = ⟨1, i'⟩) ∧
    (∀ i : (marked (q 0)).Ix, ∃ i' : (marked (q u)).Ix, go ⟨2, i⟩ = ⟨2, i'⟩) at h
  obtain ⟨k, z⟩ := v
  fin_cases k
  · cases z
    change mass (go ⟨0, ()⟩) ≤ a
    rw [h.1]
    refine (Item5CenteredAddress.bindUniv_occurrenceMass _ F w (W u) _).trans_le ?_
    change trimOccurrenceMass (.single (L u)) F w (W u) () ≤ a
    have he : trimOccurrenceMass (.single (L u)) F w (W u) () =
        W u * (Item5AddressFamily.single (L u)).cutoffMass F w := by
      have hi : () ∈ (Item5AddressFamily.single (L u)).select F := Finset.mem_univ ()
      calc
        _ = W u * (‖L u‖ₑ * w [] [] []) := ite_eq_left hi
        _ = _ := by simp [Item5AddressFamily.single, Item5AddressFamily.cutoffMass]
    exact he.trans_le (hL u)
  · change mass (go ⟨1, z⟩) ≤ c * B ((E 0).symm z)
    let p := (E 0).symm z
    have hp : E 0 p = z := (E 0).apply_symm_apply z
    have he := h.2.1 (E 0 p) (E u p) (hE u p)
    rw [hp] at he
    rw [he]
    refine (Item5CenteredAddress.bindUniv_occurrenceMass _ F w (W u) _).trans_le ?_
    change trimOccurrenceMass ((old (q u)).scale (C u)) F w (W u) (E u p) ≤ c * B p
    rw [Item5CenteredAddress.scale_occurrenceMass]
    exact mul_le_mul' (hC u) (hB u p)
  · change mass (go ⟨2, z⟩) ≤ 0
    obtain ⟨z', hz'⟩ := h.2.2 z
    rw [hz']
    refine (Item5CenteredAddress.bindUniv_occurrenceMass _ F w (W u) _).trans_le ?_
    change trimOccurrenceMass ((marked (q u)).scale (M u)) F w (W u) z' ≤ 0
    rw [Item5CenteredAddress.scale_occurrenceMass]
    simp only [trimOccurrenceMass, hzero u z', enorm_zero, zero_mul, ite_self, mul_zero, zero_le]

/-- At the birth shell, the positively allocated selected child uses
one local occurrence and the old-side ratio occurrences on the original
cutoff. The marked predecessor already vanishes term by term. -/
theorem rootedRequestMass_positiveBirth_env_of_majorants
    {D : KernelChart} {r m o f : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k)
    (ho : (item5AllocationSlots v.2.1 k).length = o + 1) (hf : (d.family.words k).length = f + 2)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) (κ b : ℝ) (hb : 0 ≤ b) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let A := X.addressRemainder j
    let T := D.item5PositiveAddressTransport.remainder X j
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let s := infraredScale D.shell j
    let p := item5BranchChildSourceSlot d.family pivot v.2.1 k ho hf (v.2.2.2.2.1 k)
    let y u := item5BranchChildSourceAnchor v.2.1 k ho (v.2.2.2.2.1 k).2
      (item5BranchAbsolutePivot u v.2.2.2.2.1 v.2.2.2.2.2 k)
    let e := ENNReal.ofReal (b ^ (f + 2) / (f + 2).factorial *
      s ^ (-engineeringDimension (f + 2) (o + 1)) * s ^ jetWordOrder p.2.2)
    ∀ (B : (Σ z : Item5RelativeSourceSlot o, (A (z.atAnchor 0)).Ix) → ENNReal) (a c : ENNReal),
      (∀ u z, item5RelativeOccurrenceRow A (T o) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s u z ≤ B z) →
      (∀ u, p.weight κ b s s (y u) *
        (if keep [] then ‖rootedSiblingLocal D K (Y.source j) d pivot v k u -
          rootedSiblingLocal D H (X.source j) d pivot v k u‖ₑ else 0) ≤ a) →
      (∀ u, ‖rootedSiblingFactor K d pivot v k u - rootedSiblingFactor H d pivot v k u‖ₑ ≤ c) →
      Env (fun u i => e * rootedRequestMass X Y j d pivot v F κ τ k keep u i)
        (a + c * ∑' i : (A (p.atAnchor 0)).Ix, B ⟨p, i⟩) := by
  intro X Y A T H K s p y e B a c hB hL hC
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let q u := rootedChildSlot d pivot v k u
  let L u := rootedSiblingLocal D K (Y.source j) d pivot v k u -
    rootedSiblingLocal D H (X.source j) d pivot v k u
  let N u := rootedSiblingFactor K d pivot v k u
  let C u := N u - rootedSiblingFactor H d pivot v k u
  let R u := rootedRequest X Y j d pivot v u k
  let E u := item5RootedBranchInheritedSourceEquiv d.family pivot v.2.1 k ho hf A T u
    v.2.2.2.2.1 v.2.2.2.2.2
  have hR u : R u = (none, [.localTerm (L u), .oldRemainder (q u) (C u),
      .markedRemainder (q u) (N u)]) := rootedRequest_eq_birthChild X Y j d pivot v u k hk
  have hq u : (q 0).translateSources u = q u :=
    item5RootedBranchChildRequest_restore d.family pivot v.2.1 v.2.2.2.2.1 v.2.2.2.2.2 k u
  have hE u (i : (A (p.atAnchor 0)).Ix) :
      HEq (X.translateRemainder u j (q 0) (E 0 i)) (E u i) :=
    (item5_rootedBranch_prefixOccurrences_restore X Y j d.family pivot v.2.1 k ho hf
      u v.2.2.2.2.1 v.2.2.2.2.2).1 i
  have hlocal u : p.weight κ b s s (y u) *
      (addressFamily A (Y.addressRemainder j) (X.addressRemainderChange Y j) none
        (.localTerm (L u))).cutoffMass F w ≤ a := by
    rw [Item5CenteredAddress.cutoffMass_localRequest_eq (D := D)]
    exact hL u
  have hold u (i : (A (p.atAnchor 0)).Ix) :
      trimOccurrenceMass (A (q u)) F w (p.weight κ b s s (y u)) (E u i) ≤ B ⟨p, i⟩ :=
    (item5RootedBranchInheritedSourceEquiv_mass_eq d.family pivot v.2.1 k ho hf A T
      u v.2.2.2.2.1 v.2.2.2.2.2 F w κ b s s i).trans_le (hB (y u) ⟨p, i⟩)
  have henv := selectedTable_env_of_local_ratio q R L C N hR
    (fun u => X.translateRemainder u j) (fun u => Y.translateRemainder u j)
    (fun u => X.translateRemainderChange Y u j) hq (fun u => rootedRequest_translated X Y j d pivot v u k)
    (fun u => P.coefficient_addressRemainderChange_eq_zero_at_birth Q j (q u))
    F w (fun u => p.weight κ b s s (y u)) E hE (fun i => B ⟨p, i⟩) a c hlocal hC hold
  refine henv.of_le (fun u i => ?_) le_rfl
  let Q' := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let addr := item5BranchAddressAt v.2.1 Q' v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  let l := Prod.fst ∘ Q'.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let x := Prod.snd ∘ Q'.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let cov (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) :=
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (item5ChildSites d.family s (Prod.snd ∘ z) (anchor ∘ (List.ofFn Q'.2.val).get) addr.1 k)))
  let S := rootedRequestFamily X Y j d pivot v u k
  let i' := rootedRequestEquiv X Y j d pivot v u k i
  let eng (S : Item5RemainderSlot) := ENNReal.ofReal (b ^ S.degree / S.degree.factorial *
    s ^ (-engineeringDimension S.degree S.word.length) * s ^ jetWordOrder S.legs)
  have hs : q u = p.atAnchor (y u) :=
    (item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u
      v.2.2.2.2.1 v.2.2.2.2.2 k).symm.trans
      (item5PinnedBranchEquiv_symm_inheritedSourceSlot d.family pivot v.2.1 k ho hf u
        v.2.2.2.2.1 v.2.2.2.2.2)
  have he : eng (q u) = e := by
    rw [hs]
    have hp : p.1 = f := rfl
    simp only [eng, e, Item5RelativeSourceSlot.atAnchor, List.length_ofFn, hp]
  have hspos : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hw : p.weight κ b s s (y u) = eng (q u) * cov Q'.1 :=
    item5_rootedBranch_positiveChild_weight_eq d.family pivot v.2.1 u
      v.2.2.2.2.1 v.2.2.2.2.2 k ho hf κ b s s hb hspos
  have hfields : jetKernelOneStepOccurrences addr.2.2.1 l x = Q'.1 :=
    @placement_fields d.pairs d.external m u Q'
  have hmass : rootedRequestMass X Y j d pivot v F κ τ k keep u i =
      cov Q'.1 * trimOccurrenceMass S F w 1 i' :=
    congrArg (fun z => cov z * trimOccurrenceMass S F w 1 i') hfields
  have hfactor : trimOccurrenceMass S F w (p.weight κ b s s (y u)) i' =
      p.weight κ b s s (y u) * trimOccurrenceMass S F w 1 i' := by
    unfold trimOccurrenceMass
    split_ifs <;> simp only [one_mul, mul_zero]
  change e * rootedRequestMass X Y j d pivot v F κ τ k keep u i ≤
    trimOccurrenceMass S F w (p.weight κ b s s (y u)) i'
  rw [hmass, ← he, ← mul_assoc, ← hw, hfactor]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
