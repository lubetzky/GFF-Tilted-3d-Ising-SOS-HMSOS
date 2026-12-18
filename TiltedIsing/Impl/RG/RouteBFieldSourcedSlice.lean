-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumTestedChildren
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRootedProducts

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchEmptyRequest

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRootedRequests
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestSibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyRequestEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestCurrent
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchSiblingMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeChildren
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnWeight
import all TiltedIsing.Impl.RG.RouteBVacuumTestedChildren
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickJetTransport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchJetWeight
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAnchorSum
import Mathlib.Tactic

/-! # Absolute sourced request slices of the positive Wick successor -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5UntouchedRootedLabel (rootedRequestMass rootedRequestFamily rootedRequestEquiv)
open Item5BranchPlacementLabel (rootedChildSlot rootedSiblingLocal rootedSiblingFactor)
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Sum the restored untouched child requests at their actual pivot.
The finite cutoff and segment filter retain both the prepared singleton
and the normalized recursive request at their original source edges. -/
theorem packet9_fieldSourcedRequest_sum {D : KernelChart} {r m : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (i : Fin (r + 2))
    (u : Pt) (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    (hc : v.2.2.2.1 i = .regular) :
    let S := rootedChildSlot d pivot v.geometry i u
    let H : Hist j := fun k => X.history k.val
    S.word ≠ [] →
    1 + KernelChart.z H ≠ 0 →
    (∑' a, rootedRequestMass X j d pivot v F κ τ i keep u a) =
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength
        (wickSpatialSites (infraredScale D.shell j) S.endpointPositions))) *
      (if d.mask i S.legs then
        ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
          ‖packet9SourcedCutoffInput (D := D) H (X.source j) F τ keep
            (X.addressRemainder j) S.word S.degree S.legs S.positions‖ₑ else 0) := by
  intro S H hw hζ
  let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (wickSpatialSites (infraredScale D.shell j) S.endpointPositions)))
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let P := X.addressRemainder j
  let L := rootedSiblingLocal D H (X.source j) d pivot v.geometry i u
  let Z := rootedSiblingFactor H d pivot v.geometry i u
  let B := rootedRequestFamily X j d pivot v u i
  have hsum : (∑' a, rootedRequestMass X j d pivot v F κ τ i keep u a) = W * B.cutoffMass F w := by
    simp_rw [Item5UntouchedRootedLabel.rootedRequestMass_eq_childCover X j d pivot v F κ τ i keep u]
    rw [ENNReal.tsum_mul_left, (rootedRequestEquiv X j d pivot v u i).tsum_eq]
    exact congrArg (W * ·) ((tsum_trimOccurrenceMass_eq B F w 1).trans (one_mul _))
  have hB : B.cutoffMass F w = (if keep [] then ‖L‖ₑ else 0) + ‖Z‖ₑ * (P S).cutoffMass F w := by
    let zero : Item5RemainderSlot → Item5AddressFamily := fun _ => .single 0
    let Q : List Item5ChildRequest := [.localTerm L, .oldRemainder S Z]
    have htable : Item5UntouchedRootedLabel.rootedRequestTable X j d pivot v u i = (none, Q) := by
      change ((if j ≠ 0 ∧ S.word = [] then some j else none), Q) = _
      rw [ite_eq_right (fun h => hw h.2)]
    unfold B rootedRequestFamily
    rw [htable, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
    change (∑ t : Fin 2, (Item5ChildRequest.addressFamily P zero zero none (Q.get t)).cutoffMass F w) = _
    rw [Fin.sum_univ_two, show Q.get 0 = .localTerm L from rfl,
      show Q.get 1 = .oldRemainder S Z from rfl,
      Item5CenteredAddress.cutoffMass_localRequest_eq (D := D) P zero zero none L F τ keep]
    simp only [Option.elim_none, Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale, w]
    rfl
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let Q := item5PinnedBranchChildRequest d.family v.2.1 p i
  have hQ : Q = S := item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u
    v.2.2.2.2.1 v.2.2.2.2.2 i
  have hl : HEq Q.legs S.legs := hQ ▸ HEq.rfl
  have hL : L = if d.mask i S.legs then
      (Item5CenteredState.localState D).prepared H (X.source j) S.word S.degree S.legs S.positions else 0 := by
    change (Item5CenteredState.localState D).childPart H (X.source j) S.word
      (v.2.2.2.1 i) d.family d.mask i p.1 (.inr ()) = _
    rw [hc, Item5CenteredState.childPart_local_regular H (X.source j) S.word hw]
    change (if d.mask i Q.legs then (Item5CenteredState.localState D).prepared H (X.source j)
      S.word Q.degree Q.legs Q.positions else 0) = _
    exact if_congr (iff_of_eq (congrArg (d.mask i) (eq_of_heq hl)))
      (congrArg (fun T : Item5RemainderSlot =>
        (Item5CenteredState.localState D).prepared H (X.source j) S.word T.degree T.legs T.positions) hQ) rfl
  have hZ : Z = if d.mask i S.legs then (1 + KernelChart.z H)⁻¹ ^ (S.degree / 2) else 0 := by
    change (if v.2.2.2.1 i = .regular ∧ d.mask i S.legs then _ else _) = _
    simp only [hc, true_and]
    rfl
  rw [hsum, hB, hL, hZ]
  by_cases hm : d.mask i S.legs
  · simp only [hm, ite_true]
    rw [sourcedCutoffInput_read H (X.source j) F τ keep P S hζ]
  · simp [hm]

/-- The absolute tested child coefficient at its field pivot. This
keeps the ordered source word and the full colour mask. -/
@[expose] noncomputable def packet9FieldSourcedSlice
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length) (owner : Fin (m + 1) → Fin (r + 2))
    (i : Fin (r + 2)) (U : SourceWord → Raw) (κ b s : ℝ)
    (x : Pt) (z : Item5ChildAllocation (L := JetLeg) d.family pivot owner i) : ENNReal :=
  let n := (d.family.words i).length
  let e j := item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i j))
  let l := fun k : Fin n => (z.1.val k).1
  let p := fun k : Fin n => (z.1.val k).2 + x
  if d.mask i l then
    ENNReal.ofReal (‖U (List.ofFn e) n l p‖ * (b ^ n / n.factorial) *
      s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append p (anchor ∘ e)))))
  else 0

/-- The ordered tests on the restored child give its exact input to the
canonical colour count, including every relative field configuration. -/
theorem packet9_tsum_fieldSourcedSlice
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length) (owner : Fin (m + 1) → Fin (r + 2))
    (i : Fin (r + 2)) (U : SourceWord → Raw) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (∑' x : Pt, ∑' z : Item5ChildAllocation (L := JetLeg) d.family pivot owner i,
      packet9FieldSourcedSlice d pivot owner i U κ b s x z *
        ∏ j : Fin (item5AllocationSlots owner i).length, ‖A (item5AllocationSlotsEquiv owner i j).val
          (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i j)))‖ₑ) =
      ∑ l, if d.mask i l then packet9TestedCoverLabelMass U
        (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s l else 0 := by
  have h := packet9_allocatedChild_testedCoverLabelMass d.family pivot owner i
    (rfl : (item5AllocationSlots owner i).length = _) (rfl : (d.family.words i).length = _)
    U A κ b s (d.mask i)
  simp only [finCongr_refl, Equiv.refl_apply, Equiv.trans_apply] at h
  rw [← h]
  refine tsum_congr fun x => tsum_congr fun z => ?_
  dsimp only [packet9FieldSourcedSlice]
  by_cases hm : d.mask i (fun k => (z.1.val k).1)
  · simp only [hm, ite_true]
    have hproduct :
        (∏ j : Fin (item5AllocationSlots owner i).length, ‖A (item5AllocationSlotsEquiv owner i j).val
          (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i j)))‖ₑ) =
        ENNReal.ofReal (∏ j : Fin (item5AllocationSlots owner i).length,
          ‖A (item5AllocationSlotsEquiv owner i j).val
            (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i j)))‖) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
      simp only [ofReal_norm]
    rw [hproduct, ← ENNReal.ofReal_mul (by positivity)]
  · simp only [hm, ite_false, zero_mul]

private theorem fieldSourcedSlice_price {r m : ℕ}
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (u : Pt)
    (Z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
    (i : Fin (r + 2)) (U : SourceWord → Raw) (κ : ℝ) (N : ENNReal)
    {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    let S := item5RootedBranchChildRequest d.family pivot owner u Z x i
    let t := item5BranchAbsolutePivot u Z x i
    ENNReal.ofReal ((b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) *
      s ^ jetWordOrder S.legs) *
      (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions))) *
        (if d.mask i S.legs then N * ‖U S.word S.degree S.legs S.positions‖ₑ else 0)) =
      N * packet9FieldSourcedSlice d pivot owner i U κ b s t (Z i) := by
  intro S t
  let z := Z i
  let e j := item5TranslateSource t (z.2 (item5AllocationSlotsEquiv owner i j))
  have hw' : S.word = List.ofFn e := by
    change (((item5AllocationSlots owner i).map z.2).map (item5TranslateSource t)) = _
    rw [List.map_map, ← List.ofFn_getElem_eq_map]
    rfl
  let p (k : Fin (d.family.words i).length) := (z.1.val k).2 + t
  have hcover : wickSpatialSites s S.endpointPositions = wickSpatialSites s (Fin.append p (anchor ∘ e)) := by
    unfold Item5RemainderSlot.endpointPositions
    rw [show S.positions = p from rfl, hw']
    exact Item5RelativeSourceSlot.append_sites_ofFn s p e
  let w := Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions))
  let w' := Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append p (anchor ∘ e))))
  let g := (b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) * s ^ jetWordOrder S.legs
  dsimp only [packet9FieldSourcedSlice]
  change ENNReal.ofReal g * (ENNReal.ofReal w *
    (if d.mask i S.legs then N * ‖U S.word S.degree S.legs S.positions‖ₑ else 0)) =
    N * (if d.mask i S.legs then ENNReal.ofReal
      (‖U (List.ofFn e) S.degree S.legs p‖ * (b ^ S.degree / S.degree.factorial) *
        s ^ ((S.degree : ℝ) / 2) * s ^ jetWordOrder S.legs * w') else 0)
  have hweight : w = w' := congrArg (fun Q => Real.exp (κ * wickSpatialLength Q)) hcover
  rw [hweight, hw']
  by_cases hm : d.mask i S.legs
  · simp only [hm, ite_true]
    have hg : 0 ≤ g := by dsimp [g]; positivity
    have hnorm : 0 ≤ ‖U (List.ofFn e) S.degree S.legs p‖ := norm_nonneg _
    rw [show ‖U (List.ofFn e) S.degree S.legs p‖ * (b ^ S.degree / S.degree.factorial) *
        s ^ ((S.degree : ℝ) / 2) * s ^ jetWordOrder S.legs =
        ‖U (List.ofFn e) S.degree S.legs p‖ * g by unfold g; ring,
      ENNReal.ofReal_mul (mul_nonneg hnorm hg), ENNReal.ofReal_mul hnorm, ofReal_norm]
    change ENNReal.ofReal g * (ENNReal.ofReal w' * (N * ‖U (List.ofFn e) S.degree S.legs p‖ₑ)) = _
    ac_rfl
  · simp only [hm, ite_false, mul_zero]

/-- The cutoff readout of a sourced Wick child is local to the child
pivot. The field-degree price is the one used by the colour count. -/
theorem packet9_fieldSourcedRequest_pricedSlice {D : KernelChart} {r m : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (i : Fin (r + 2))
    (u : Pt) (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) (hc : v.2.2.2.1 i = .regular) :
    let S := rootedChildSlot d pivot v.geometry i u
    let H : Hist j := fun k => X.history k.val
    let s := infraredScale D.shell j
    let t := item5BranchAbsolutePivot u v.2.2.2.2.1 v.2.2.2.2.2 i
    S.word ≠ [] →
    1 + KernelChart.z H ≠ 0 →
    ENNReal.ofReal ((b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) *
      s ^ jetWordOrder S.legs) * (∑' a, rootedRequestMass X j d pivot v F κ τ i keep u a) =
    ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
      packet9FieldSourcedSlice d pivot v.2.1 i
        (packet9SourcedCutoffInput (D := D) H (X.source j) F τ keep (X.addressRemainder j))
        κ b s t (v.2.2.2.2.1 i) := by
  intro S H s t hw hζ
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  rw [packet9_fieldSourcedRequest_sum X j d pivot v i u F κ τ keep hc hw hζ]
  exact fieldSourcedSlice_price d pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 i
    (packet9SourcedCutoffInput (D := D) H (X.source j) F τ keep (X.addressRemainder j)) κ
    (‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ) hb hs

/-- The marked child of a positive-field branch is the actual
chronological difference on the restored request. The zero local and
old rows contribute zero on the original cutoff. -/
theorem packet9_fieldInheritedMarkedRequest_sum
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k)
    (hH : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (u : Pt) (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    (hc : v.2.2.2.1.1 k = .regular) :
    let S := rootedChildSlot d pivot v k u
    let H : Hist j := fun i => X.history i.val
    (∑' a, Item5BranchPlacementLabel.rootedRequestMass X Y j d pivot v F κ τ k keep u a) =
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength
        (wickSpatialSites (infraredScale D.shell j) S.endpointPositions))) *
      (if d.mask k S.legs then
        ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
          ‖packet9RemainderCutoffKernel D F τ keep (X.addressRemainderChange Y j)
            S.word S.degree S.legs S.positions‖ₑ else 0) := by
  intro S H
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let ζ := if v.2.2.2.1.1 k = .regular ∧ d.mask k S.legs then
    (1 + KernelChart.z H)⁻¹ ^ (S.degree / 2) else 0
  let P := X.addressRemainder j
  let Q := Y.addressRemainder j
  let C := X.addressRemainderChange Y j
  let B := Item5BranchPlacementLabel.rootedRequestFamily X Y j d pivot v u k
  have hB : B.cutoffMass F w = ‖ζ‖ₑ * (C S).cutoffMass F w := by
    have htable : Item5BranchPlacementLabel.rootedRequest X Y j d pivot v u k =
        (none, Item5CenteredAddress.unaryInheritedRequests S ζ) :=
      Item5BranchPlacementLabel.rootedRequest_eq_inheritedMarked_of_current X Y j d pivot v u k hk hH hΓ
    unfold B Item5BranchPlacementLabel.rootedRequestFamily
    rw [htable, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
    let L := Item5CenteredAddress.unaryInheritedRequests S ζ
    change (∑ a : Fin 3, (Item5ChildRequest.addressFamily P Q C none (L.get a)).cutoffMass F w) = _
    rw [Fin.sum_univ_three, show L.get 0 = .localTerm 0 from rfl,
      show L.get 1 = .oldRemainder S 0 from rfl, show L.get 2 = .markedRemainder S ζ from rfl]
    simp only [Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale, enorm_zero, zero_mul,
      add_zero]
    have hz : (Item5AddressFamily.single 0).cutoffMass F w = 0 := by
      simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single]
    rw [hz, zero_add]
  have hsum := Item5BranchPlacementLabel.rootedRequestMass_tsum_eq_cutoffMass
    X Y j d pivot v F κ τ k keep u
  dsimp only at hsum
  rw [hsum]
  have hcover := item5_rootedBranch_childCover_eq d.family pivot v.2.1 u
    v.2.2.2.2.1 v.2.2.2.2.2 k (infraredScale D.shell j)
  dsimp only at hcover
  refine (congrArg (fun e => ENNReal.ofReal (Real.exp (κ * wickSpatialLength e)) *
    B.cutoffMass F w) hcover).trans ?_
  change ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (wickSpatialSites (infraredScale D.shell j) S.endpointPositions))) * B.cutoffMass F w = _
  rw [hB, packet9RemainderCutoffKernel_enorm D F τ keep C S]
  unfold ζ
  simp only [hc, true_and]
  by_cases hm : d.mask k S.legs
  · simp only [hm, ite_true]
    rfl
  · simp only [hm, ite_false, enorm_zero, zero_mul]

/-- Restore every child jet factor from the contracted entries and the
outgoing jet weight. The outgoing scale can be smaller than the
incoming one, as it is at the successor. -/
theorem packet9_field_parentLegCosts_mul_outgoingJet_le
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 2)) (h : ChannelIx d.family)
    (pivot : ∀ i, Fin (d.family.words i).length) (owner : Fin (m + 1) → Fin (r + 2))
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (L : ∀ i, Option (WickSineLeaf d.family i)) {R s t : ℝ}
    (hR : 0 ≤ R) (hs : 0 ≤ s) (ht : 0 ≤ t) (hts : t ≤ s) :
    let α i := (jetKernelOneStepRelativeOccurrence d.family pivot (fun i => (z i).1) i).1
    let B (i : Fin d.pairs) := Fin.castAdd d.external (Fin.castAdd d.pairs i)
    let W (i : Fin d.pairs) := Fin.castAdd d.external (Fin.natAdd d.pairs i)
    let f i := item5CenteredLegCost R s (wickSineAxis L (B i)) (α (B i))
    let g i := item5CenteredLegCost R s (wickSineAxis L (W i)) (α (W i))
    let k := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
    t ^ jetWordOrder (α ∘ Fin.natAdd (d.pairs + d.pairs)) *
      ((∏ v, f (jetKernelOneStepHistoryBlackEmbedding h.2.val (k v)) *
        g (jetKernelOneStepHistoryWhiteEmbedding h.2.val (k v))) *
        ((∏ i, f (contractionResidualBlack h.2.val i)) *
         ∏ i, g (contractionResidualWhite h.2.val i))) ≤
      ∏ i, (L i).elim 1 (fun _ => R) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val) := by
  intro α B W f g k
  rw [Equiv.prod_comp k (fun j => f (jetKernelOneStepHistoryBlackEmbedding h.2.val j) *
    g (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)),
    wickHistory_slotFactor_product h.2.val (contractionHistory_le h.2.val) f g]
  let e := jetWordOrder (α ∘ Fin.natAdd (d.pairs + d.pairs))
  let p := jetWordOrder (α ∘ B) + jetWordOrder (α ∘ W)
  let C := ∏ i, (L i).elim 1 (fun _ => R)
  have hC : 0 ≤ C := by
    refine Finset.prod_nonneg fun i _ => ?_
    cases L i <;> simp [hR]
  have hraw : (∏ i, f i) * (∏ i, g i) = C * s ^ p :=
    wickSineAxis_jetFactor_product L R s (α ∘ B) (α ∘ W)
  change t ^ e * ((∏ i, f i) * (∏ i, g i)) ≤ _
  rw [hraw]
  calc
    _ ≤ s ^ e * (C * s ^ p) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hts _) (mul_nonneg hC (pow_nonneg hs _))
    _ = C * s ^ (p + e) := by rw [pow_add s p e]; ac_rfl
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 2
      have hsum := item5_ordinaryBranch_jetOrder d.family α
      change (∑ i, jetWordOrder (α ∘ (d.family.words i).get)) = p + e at hsum
      refine hsum.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      exact congrArg jetWordOrder
        (Item5BranchPlacementLabel.relativeOccurrence_childLegs d.family pivot owner z i)

/-- The unmarked sourced sibling of an inherited Wick mark retains the
prepared leaf and reads its recursive coefficient from the cursor on
its side of the chronological telescope. -/
theorem packet9_fieldInheritedSiblingRequest_sum
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k i : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hik : i ≠ k)
    (hH : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (u : Pt) (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    (hc : v.2.2.2.1.1 i = .regular) :
    let S := rootedChildSlot d pivot v i u
    let H : Hist j := fun a => X.history a.val
    S.word ≠ [] → 1 + KernelChart.z H ≠ 0 →
    (∑' a, Item5BranchPlacementLabel.rootedRequestMass X Y j d pivot v F κ τ i keep u a) =
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength
        (wickSpatialSites (infraredScale D.shell j) S.endpointPositions))) *
      (if d.mask i S.legs then
        ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
          ‖packet9SourcedCutoffInput (D := D) H (X.source j) F τ keep
            (if i < k then Y.addressRemainder j else X.addressRemainder j)
            S.word S.degree S.legs S.positions‖ₑ else 0) := by
  intro S H hw hζ
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let P := X.addressRemainder j
  let Q := Y.addressRemainder j
  let C := X.addressRemainderChange Y j
  let R := if i < k then Q else P
  let B := Item5BranchPlacementLabel.rootedRequestFamily X Y j d pivot v u i
  let L := rootedSiblingLocal D H (X.source j) d pivot v i u
  let Z := rootedSiblingFactor H d pivot v i u
  have hB : B.cutoffMass F w = (if keep [] then ‖L‖ₑ else 0) + ‖Z‖ₑ * (R S).cutoffMass F w := by
    have hs := Item5BranchPlacementLabel.rootedRequest_eq_inheritedSibling_of_current
      X Y j d pivot v u k i hk hik hH hΓ
    have htable : Item5BranchPlacementLabel.rootedRequest X Y j d pivot v u i =
        (none, Item5ChildRequest.siblingRequests (decide (i < k)) S L Z) := by
      dsimp only at hs
      rw [show (if j ≠ 0 ∧ (rootedChildSlot d pivot v i u).word = [] then some j else none) =
          (none : Option ℕ) from ite_eq_right (fun h => hw h.2)] at hs
      exact hs
    unfold B Item5BranchPlacementLabel.rootedRequestFamily
    rw [htable, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
    let T := Item5ChildRequest.siblingRequests (decide (i < k)) S L Z
    change (∑ a : Fin 2, (Item5ChildRequest.addressFamily P Q C none (T.get a)).cutoffMass F w) = _
    rw [Fin.sum_univ_two]
    have hlocal := Item5CenteredAddress.cutoffMass_localRequest_eq (D := D) P Q C none L F τ keep
    rw [show T.get 0 = .localTerm L from rfl, hlocal]
    by_cases hi : i < k
    · have hnew : T.get 1 = .newRemainder S Z := by
        change (if decide (i < k) then Item5ChildRequest.newRemainder S Z else .oldRemainder S Z) = _
        simp [hi]
      rw [hnew, Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale]
      simp only [R, hi, ite_true]
      rfl
    · have hold : T.get 1 = .oldRemainder S Z := by
        change (if decide (i < k) then Item5ChildRequest.newRemainder S Z else .oldRemainder S Z) = _
        simp [hi]
      rw [hold, Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale]
      simp only [R, hi, ite_false]
      rfl
  have hsum := Item5BranchPlacementLabel.rootedRequestMass_tsum_eq_cutoffMass
    X Y j d pivot v F κ τ i keep u
  dsimp only at hsum
  rw [hsum]
  have hcover := item5_rootedBranch_childCover_eq d.family pivot v.2.1 u
    v.2.2.2.2.1 v.2.2.2.2.2 i (infraredScale D.shell j)
  dsimp only at hcover
  refine (congrArg (fun e => ENNReal.ofReal (Real.exp (κ * wickSpatialLength e)) *
    B.cutoffMass F w) hcover).trans ?_
  change ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (wickSpatialSites (infraredScale D.shell j) S.endpointPositions))) * B.cutoffMass F w = _
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let T := item5PinnedBranchChildRequest d.family v.2.1 p i
  have hT : T = S := item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u
    v.2.2.2.2.1 v.2.2.2.2.2 i
  have hl : HEq T.legs S.legs := hT ▸ HEq.rfl
  have hL : L = if d.mask i S.legs then
      (Item5CenteredState.localState D).prepared H (X.source j) S.word S.degree S.legs S.positions else 0 := by
    change (Item5CenteredState.localState D).childPart H (X.source j) S.word
      (v.2.2.2.1.1 i) d.family d.mask i p.1 (.inr ()) = _
    rw [hc, Item5CenteredState.childPart_local_regular H (X.source j) S.word hw]
    change (if d.mask i T.legs then (Item5CenteredState.localState D).prepared H (X.source j)
      S.word T.degree T.legs T.positions else 0) = _
    exact if_congr (iff_of_eq (congrArg (d.mask i) (eq_of_heq hl)))
      (congrArg (fun E : Item5RemainderSlot =>
        (Item5CenteredState.localState D).prepared H (X.source j) S.word E.degree E.legs E.positions) hT) rfl
  have hZ : Z = if d.mask i S.legs then (1 + KernelChart.z H)⁻¹ ^ (S.degree / 2) else 0 := by
    change (if v.2.2.2.1.1 i = .regular ∧ d.mask i S.legs then _ else _) = _
    simp only [hc, true_and]
    rfl
  rw [hB, hL, hZ]
  by_cases hm : d.mask i S.legs
  · simp only [hm, ite_true]
    rw [sourcedCutoffInput_read H (X.source j) F τ keep R S hζ]
  · simp [hm]

/-- Price the sourced child of an inherited positive-field Wick term.
The selected child uses the chronological difference. Its sourced
siblings use the complete cutoff input on the appropriate prefix. -/
theorem packet9_fieldInheritedSourcedRequest_pricedSlice
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k i : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k)
    (hH : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (u : Pt) (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) (hc : v.2.2.2.1.1 i = .regular) :
    let S := rootedChildSlot d pivot v i u
    let H : Hist j := fun a => X.history a.val
    let s := infraredScale D.shell j
    let t := item5BranchAbsolutePivot u v.2.2.2.2.1 v.2.2.2.2.2 i
    let U := if i = k then packet9RemainderCutoffKernel D F τ keep (X.addressRemainderChange Y j)
      else packet9SourcedCutoffInput (D := D) H (X.source j) F τ keep
        (if i < k then Y.addressRemainder j else X.addressRemainder j)
    S.word ≠ [] → 1 + KernelChart.z H ≠ 0 →
    ENNReal.ofReal ((b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) *
      s ^ jetWordOrder S.legs) *
      (∑' a, Item5BranchPlacementLabel.rootedRequestMass X Y j d pivot v F κ τ i keep u a) =
    ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
      packet9FieldSourcedSlice d pivot v.2.1 i U κ b s t (v.2.2.2.2.1 i) := by
  intro S H s t U hw hζ
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hsum :
      (∑' a, Item5BranchPlacementLabel.rootedRequestMass X Y j d pivot v F κ τ i keep u a) =
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions))) *
        (if d.mask i S.legs then
          ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
            ‖U S.word S.degree S.legs S.positions‖ₑ else 0) := by
    by_cases hi : i = k
    · subst i
      simpa only [U, ite_true] using
        packet9_fieldInheritedMarkedRequest_sum X Y j d pivot v k hk hH hΓ u F κ τ keep hc
    · simpa only [U, hi, ite_false] using
        packet9_fieldInheritedSiblingRequest_sum X Y j d pivot v k i hk hi hH hΓ u F κ τ keep hc hw hζ
  rw [hsum]
  exact fieldSourcedSlice_price d pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 i U κ
    (‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ) hb hs

end TiltedIsing.Impl.RG.Weak51
end
