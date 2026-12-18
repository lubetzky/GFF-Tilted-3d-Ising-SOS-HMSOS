-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyRequestEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeBranch
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChildActivity

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedInitialPath
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedRequestMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChildCover
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySpatialSum
import Mathlib.Tactic.Abel

/-! # Empty allocations use the original ordinary complete-label input -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- On a strictly positive inherited shell an empty allocation of a
sourced branch is exactly the ordinary pinned input at its field pivot.
The centered local part bears the same shell tag. The bridge applies
both to the selected marked child and to untouched siblings, before
pricing any signed displacement. -/
theorem rootedRequestMass_empty_env_of_ordinaryPinnedInput
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ) (hj : j ≠ 0)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (k i : Fin (r + 2))
    (hi : item5AllocationSlots owner i = []) (hh : X.history j = Y.history j)
    (hΓ : X.source j = Y.source j)
    (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
    (c : Fin (r + 2) → Item5InputComponent)
    (z : (a : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner a)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
    (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 ≤ b) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell j
    let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
    let a := d.family
    let α i := (jetKernelOneStepRelativeOccurrence a pivot (fun i => (z i).1) i).1
    let n := (a.words i).length
    let g := b ^ n / n.factorial * s ^ (-engineeringDimension n 0)
    let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
    Env (fun u p => e * rootedRequestMass X Y j d pivot v F κ τ i keep u p)
      (ENNReal.ofReal g *
        X.ordinaryPinnedBranchInput Y j F κ τ keep a d.mask c k i α (z i).1.val) := by
  intro s v a α n g e
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let q := (item5PinnedBranchEquiv a pivot owner 0).symm (z, x)
  let addr := item5BranchAddressAt owner q h c (.inl k)
  let H : Hist j := fun k => X.history k.val
  let P := if i < k then Y else X
  let K : Hist j := fun k => P.history k.val
  let base := item5BranchAbsolutePivot 0 z x i
  let y := (z i).1.val
  let p : Item5RemainderSlot := ⟨[], n, Prod.fst ∘ y, Prod.snd ∘ y⟩
  let center (j) := ((q.1 j).1, (q.1 j).2 - base)
  let centered := item5CentresForChild a i α y
  have halpha : Prod.fst ∘ center = α := by
    funext t
    obtain ⟨⟨k, j⟩, rfl⟩ := a.wordSlotsEquiv.surjective t
    change (q.1 ((a.words k).get j)).1 = (jetKernelOneStepRelativeOccurrence a pivot
      (fun v => (z v).1) ((a.words k).get j)).1
    rw [item5PinnedBranchEquiv_symm_word]
    unfold jetKernelOneStepRelativeOccurrence
    have ht : (⟨a.owner ((a.words k).get j), a.wordSlot ((a.words k).get j)⟩ :
        Σ v : Fin (r + 2), Fin (a.words v).length) = ⟨k, j⟩ :=
      a.word_slots_bijective.1 (a.get_wordSlot ((a.words k).get j))
    exact (congrArg (fun v : Σ i : Fin (r + 2), Fin (a.words i).length =>
      ((z v.1).1.val v.2).1) ht).symm
  have hcenter (t : Fin n) : center ((a.words i).get t) = y t := by
    unfold center
    rw [item5PinnedBranchEquiv_symm_word]
    exact Prod.ext rfl (add_sub_cancel_right _ _)
  have hpos : Prod.snd ∘ center ∘ (a.words i).get = p.positions :=
    funext fun t => congrArg Prod.snd (hcenter t)
  have hlast : K (Fin.last j) = H (Fin.last j) := by
    change P.history j = X.history j
    by_cases hik : i < k <;> simp only [P, hik, ite_true, ite_false, hh]
  have hsource : P.source j = X.source j := by
    by_cases hik : i < k <;> simp only [P, hik, ite_true, ite_false, hΓ]
  have hU : (Item5CenteredState.localState D).component K (P.source j) [] (c i) =
      (Item5CenteredState.localState D).component H (X.source j) [] (c i) := by
    rw [hsource]
    exact Item5CenteredState.component_eq_of_last _ K H hlast _ _ _
  have hsite : Item5AddressFamily.allSegmentsWeight D τ keep [some j] [] [] =
      if keep [some j] then 1 else 0 := by
    simp [Item5AddressFamily.allSegmentsWeight]
  have hcut : (rootedRequestFamily X Y j d pivot v 0 i).cutoffMass F w =
      X.ordinaryInheritedChildMass Y j F τ keep a d.mask c k i center := by
    have hR := item5_rootedBranch_emptyChild_cutoffMass_eq pivot owner 0 z x h c k i hi
      H (X.source j) d.mask X Y F τ keep
    let hY : Hist j := fun u => Y.history u.val
    let l := Prod.fst ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    let x' := Prod.snd ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    have hreq : rootedRequest X Y j d pivot v 0 i =
        (Item5CenteredAddress.inheritedLocalSite j addr k i,
          addr.childRequests (D := D) H H (X.source j) (X.source j) d.mask l x' i) := by
      apply Prod.ext
      · let e := List.ofFn q.2.val
        change (if j ≠ 0 ∧ subword e addr.1 i = [] ∧ decide (i = k) = false then some j else none) = _
        unfold Item5CenteredAddress.inheritedLocalSite
        by_cases hik : i = k <;> simp [hik, e]
      · change addr.childRequests (D := D) H hY (X.source j) (Y.source j) d.mask l x' i = _
        rw [← hΓ]
        exact addr.childRequests_eq_of_last H hY hh (X.source j) d.mask l x' i
    unfold Item5PrimitivePrefix.ordinaryInheritedChildMass
    dsimp only
    rw [hU, hsite]
    simp only [show (fun t => (center ((a.words i).get t)).1) = p.legs from
      funext fun t => congrArg Prod.fst (hcenter t),
      show (fun t => (center ((a.words i).get t)).2) = p.positions from hpos]
    let mass (req : Option ℕ × List Item5ChildRequest) :=
      (Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) req.1 req.2).cutoffMass F w
    change mass (rootedRequest X Y j d pivot v 0 i) = _
    refine (congrArg mass hreq).trans (hR.trans ?_)
    dsimp only
    rw [ite_eq_right hj]
    have hP : (if i < k then Y.addressRemainder j else X.addressRemainder j) =
        P.addressRemainder j := by unfold P; split <;> rfl
    rw [hP]
    let R := if c i = .regular ∧ d.mask i p.legs then ‖(1 + KernelChart.z H)⁻¹ ^ (n / 2)‖ₑ else 0
    let L := ‖(item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
      (X.source j) [] (c i)) i center).2‖ₑ
    let M := R * (P.addressRemainder j p).cutoffMass F w
    let E := R * (X.addressRemainderChange Y j p).cutoffMass F w
    change (if i = k then E else (if keep [some j] then L else 0) + M) =
      if i = k then E else L * (if keep [some j] then 1 else 0) + M
    by_cases ht : keep [some j] <;> simp only [ht, ite_true, ite_false, mul_one, mul_zero]
  have hm : X.ordinaryInheritedChildMass Y j F τ keep a d.mask c k i center =
      X.ordinaryInheritedChildMass Y j F τ keep a d.mask c k i centered :=
    X.ordinaryInheritedChildMass_congr Y j F τ keep a d.mask c k i halpha
      (hpos.trans (funext fun t => (item5CentresForChild_word a i α y t).symm))
  have hcover :
      wickSpatialLength (item5ChildSites a s (Prod.snd ∘ q.1)
        (anchor ∘ (List.ofFn q.2.val).get) addr.1 i) =
      wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y)) := by
    let S := item5RootedBranchChildRequest a pivot owner 0 z x i
    have hS : S = ⟨[], n, Prod.fst ∘ y, fun j => (y j).2 + base⟩ := by
      unfold S item5RootedBranchChildRequest
      rw [hi, List.map_nil]; rfl
    have hcov : item5ChildSites a s (Prod.snd ∘ q.1) (anchor ∘ (List.ofFn q.2.val).get) addr.1 i =
        wickSpatialSites s S.endpointPositions :=
      item5_rootedBranch_childCover_eq a pivot owner 0 z x i s
    rw [hS, Item5RemainderSlot.endpointPositions_nil] at hcov
    exact (congrArg wickSpatialLength hcov).trans
      (wickSpatialLength_sites_translate s (Prod.snd ∘ y) base)
  refine ⟨fun p => e * rootedRequestMass X Y j d pivot v F κ τ i keep 0 p, ?_, ?_⟩
  · intro u p
    have hu : rootedRequestMass X Y j d pivot v F κ τ i keep u p =
        rootedRequestMass X Y j d pivot v F κ τ i keep 0 p := by
      by_cases hik : i = k
      · subst i
        exact rootedRequestMass_emptyMarked_eq_zeroAnchor_of_current X Y j d pivot v k
          rfl hh hΓ hi F κ τ keep u p
      · exact rootedRequestMass_emptySibling_eq_zeroAnchor_of_current X Y j d pivot v k i
          rfl hik hh hΓ hi F κ τ keep u p
    exact (congrArg (e * ·) hu).le
  · have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hg : 0 ≤ g := by unfold g; positivity
    rw [ENNReal.tsum_mul_left, rootedRequestMass_tsum_eq_cutoffMass X Y j d pivot v F κ τ i keep 0]
    change e * (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (item5ChildSites a s (Prod.snd ∘ q.1)
      (anchor ∘ (List.ofFn q.2.val).get) addr.1 i))) *
      (rootedRequestFamily X Y j d pivot v 0 i).cutoffMass F w) ≤ _
    rw [hcut, hm, hcover]
    unfold e Item5PrimitivePrefix.ordinaryPinnedBranchInput
    dsimp only
    rw [ENNReal.ofReal_mul hg, ENNReal.ofReal_mul (pow_nonneg hs.le _)]
    simp only [mul_assoc]
    exact le_rfl

private def fieldPivotEquiv {n : ℕ} (p q : Fin n) :
    {y : Fin n → JetLeg × Pt // (y p).2 = 0} ≃
      {y : Fin n → JetLeg × Pt // (y q).2 = 0} where
  toFun y := ⟨fun j => ((y.val j).1, (y.val j).2 - (y.val q).2), sub_self _⟩
  invFun y := ⟨fun j => ((y.val j).1, (y.val j).2 - (y.val p).2), sub_self _⟩
  left_inv y := by
    apply Subtype.ext
    funext j
    refine Prod.ext rfl ?_
    change (y.val j).2 - (y.val q).2 - ((y.val p).2 - (y.val q).2) = (y.val j).2
    rw [y.property]
    abel
  right_inv y := by
    apply Subtype.ext
    funext j
    refine Prod.ext rfl ?_
    change (y.val j).2 - (y.val p).2 - ((y.val q).2 - (y.val p).2) = (y.val j).2
    rw [y.property]
    abel

/-- Changing the pinned field of an empty allocation preserves its
complete-label mass. In particular the ordinary estimate may use a
centered slope's fixed slot even when the sourced branch reindexing
uses a pivot chosen before the child labels. -/
theorem ordinaryPinnedBranchInput_tsum_eq_of_fieldPivots
    {D : KernelChart} {r q n : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (α : Fin (q + q + n) → JetLeg) (p p' : Fin (a.words i).length) :
    let I (v : Fin (a.words i).length) :=
      {y : Fin (a.words i).length → JetLeg × Pt // (y v).2 = 0}
    let W (y : Fin (a.words i).length → JetLeg × Pt) :=
      if Prod.fst ∘ y = α ∘ (a.words i).get then
        X.ordinaryPinnedBranchInput Y j F κ τ keep a mask c k i α y else 0
    (∑' y : I p, W y.val) = ∑' y : I p', W y.val := by
  intro I W
  let E := fieldPivotEquiv p p'
  refine Eq.trans ?_ (E.tsum_eq (fun (y : I p') => W y.val))
  apply tsum_congr
  intro y
  let t := -(y.val p').2
  let z := item5CentresForChild a i α y.val
  let z' := item5CentresForChild a i α (E y).val
  have hpos : Prod.snd ∘ (E y).val = fun j => (y.val j).2 + t := by
    funext j
    exact sub_eq_add_neg _ _
  have hword : Prod.snd ∘ z' ∘ (a.words i).get =
      Prod.snd ∘ (fun j => ((z j).1, (z j).2 + t)) ∘ (a.words i).get := by
    funext j
    change (item5CentresForChild a i α (E y).val ((a.words i).get j)).2 =
      (item5CentresForChild a i α y.val ((a.words i).get j)).2 + t
    rw [item5CentresForChild_word, item5CentresForChild_word]
    exact congrFun hpos j
  have hmass : X.ordinaryInheritedChildMass Y j F τ keep a mask c k i z' =
      X.ordinaryInheritedChildMass Y j F τ keep a mask c k i z :=
    (X.ordinaryInheritedChildMass_congr Y j F τ keep a mask c k i
      (z := z') (z' := fun u => ((z u).1, (z u).2 + t)) rfl hword).trans
      (X.ordinaryInheritedChildMass_translate Y j F τ keep a mask c k i z t)
  have hlabels : Prod.fst ∘ (E y).val = Prod.fst ∘ y.val := rfl
  have hW : X.ordinaryPinnedBranchInput Y j F κ τ keep a mask c k i α (E y).val =
      X.ordinaryPinnedBranchInput Y j F κ τ keep a mask c k i α y.val := by
    let s := infraredScale D.shell j
    let weight (x : Fin (a.words i).length → Pt) :=
      ENNReal.ofReal (s ^ jetWordOrder (α ∘ (a.words i).get) *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))
    change weight (Prod.snd ∘ (E y).val) * X.ordinaryInheritedChildMass Y j F τ keep a mask c k i z' =
      weight (Prod.snd ∘ y.val) * X.ordinaryInheritedChildMass Y j F τ keep a mask c k i z
    unfold weight
    rw [hmass, hpos, wickSpatialLength_sites_translate]
    rfl
  have ht : Prod.fst ∘ (E y).val = α ∘ (a.words i).get ↔
      Prod.fst ∘ y.val = α ∘ (a.words i).get := by rw [hlabels]
  exact (if_congr ht hW rfl).symm

/-- The old-unit sine label price applies at the sourced branch's
field pivot, as an inequality of nonnegative masses on the cutoff.
The radius appears only for a selected centered slope. -/
theorem ordinaryPinnedBranchInput_sine_tsum_le_of_labelActivity
    {D : KernelChart} {r q n : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (hD : D.loc = .sine) (hh : X.history (j + 1) = Y.history (j + 1))
    (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (hdeg : 2 ≤ (a.words i).length) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (α : Fin (q + q + n) → JetLeg) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun u => X.history u.val
    let ζ := 1 + KernelChart.z H
    let L v := (item5CenteredChild a mask
      ((Item5CenteredState.localState D).component H (X.source (j + 1)) [] (c v))
      v (fun u => (α u, 0))).1
    let l := α ∘ (a.words i).get
    let W (y : Fin (a.words i).length → JetLeg × Pt) :=
      if Prod.fst ∘ y = l then
        X.ordinaryPinnedBranchInput Y (j + 1) F κ τ keep a mask c k i α y else 0
    ζ ≠ 0 →
    Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ keep k i) κ b s s < ⊤ →
    ENNReal.ofReal ((L i).elim 1 (fun _ => R)) *
      (∑' y : {y : Fin (a.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}, W y.val) ≤
      ENNReal.ofReal (‖ζ⁻¹ ^ ((a.words i).length / 2)‖ *
        (if mask i l then X.inheritedSineLabelSlice Y j F κ τ R keep k i (c i) _ l else 0)) := by
  intro s H ζ L l W hζ hmass
  let p := wickSinePivot L pivot i
  let I := {y : Fin (a.words i).length → JetLeg × Pt // (y p).2 = 0}
  let U (y : I) := (W y.val).toReal
  let C := (L i).elim 1 (fun _ => R)
  have hC : 0 ≤ C := by unfold C; cases L i <;> simp [hR]
  have hval (y : I) : ENNReal.ofReal (U y) = W y.val := by
    apply ENNReal.ofReal_toReal
    unfold W
    split_ifs
    · exact (ordinaryPinnedBranchInput_lt_top X Y (j + 1) F κ τ keep a mask c k i α y.val).ne
    · exact ENNReal.zero_ne_top
  obtain ⟨hsum, hbound⟩ := X.ordinaryPinnedBranchInput_sine_activity_of_regularMass Y j hD
    F κ τ b R hb hR keep a mask c k i hdeg pivot α hh hζ hmass
  have heq : (∑' y : {y : Fin (a.words i).length → JetLeg × Pt //
      (y (pivot i)).2 = 0}, W y.val) = ∑' y : I, W y.val :=
    ordinaryPinnedBranchInput_tsum_eq_of_fieldPivots X Y (j + 1) F κ τ keep
      a mask c k i α (pivot i) p
  change ENNReal.ofReal C * (∑' y : {y : Fin (a.words i).length → JetLeg × Pt //
    (y (pivot i)).2 = 0}, W y.val) ≤ _
  rw [heq]
  -- Re-express the pinned nonnegative sum as the real activity sum.
  have hsum' : (∑' y : I, W y.val) = ENNReal.ofReal (∑' y, U y) :=
    (tsum_congr fun y => (hval y).symm).trans
      ((ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg)
        (show Summable U from hsum)).symm)
  rw [hsum', ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal hbound

/-- A child's centered coefficient and chosen slope orientation use
only the original slots of that child. -/
theorem item5CenteredChild_eq_of_wordSlots {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (U : Item5InputComponent.Value) (i : Fin (r + 1))
    {z z' : Fin (q + q + n) → JetLeg × Pt}
    (hw : z ∘ (a.words i).get = z' ∘ (a.words i).get) :
    item5CenteredChild a mask U i z = item5CenteredChild a mask U i z' := by
  have hlegs : (fun j => (z ((a.words i).get j)).1) = fun j => (z' ((a.words i).get j)).1 :=
    congrArg (Prod.fst ∘ ·) hw
  have hpos : (fun j => (z ((a.words i).get j)).2) = fun j => (z' ((a.words i).get j)).2 :=
    congrArg (Prod.snd ∘ ·) hw
  have horient (w t : Fin 2) :
      item5OrientedSlope a i (Prod.fst ∘ z) w t =
        item5OrientedSlope a i (Prod.fst ∘ z') w t := by
    have htest (L : WickSineLeaf a i) :
        (fun j : Fin 2 => (Prod.fst ∘ z) ((a.words i).get (Fin.cast L.length_eq.symm (L.order j)))) =
          fun j => (Prod.fst ∘ z') ((a.words i).get (Fin.cast L.length_eq.symm (L.order j))) :=
      congrArg (fun f : Fin (a.words i).length → JetLeg => fun j : Fin 2 =>
        f (Fin.cast L.length_eq.symm (L.order j))) hlegs
    unfold item5OrientedSlope
    simp_rw [htest]
  rcases hU : U.slope with _ | ⟨⟨w, t⟩, c⟩
  · simp only [item5CenteredChild, hU]
    exact congrArg₂ (fun l x => (none, if mask i l then U.regular _ l x else 0)) hlegs hpos
  · simp only [item5CenteredChild, hU]
    let value (p : Option (WickSineLeaf a i) × (Fin (a.words i).length → JetLeg))
        (x : Fin (a.words i).length → Pt) :=
      match p.1 with
      | none => (none, (0 : ℂ))
      | some leaf => (some leaf, if mask i p.2 ∧ x leaf.moving = x leaf.fixed then
          c * leaf.amplitude else 0)
    have hp : (item5OrientedSlope a i (Prod.fst ∘ z) w t, fun j => (z ((a.words i).get j)).1) =
        (item5OrientedSlope a i (Prod.fst ∘ z') w t, fun j => (z' ((a.words i).get j)).1) :=
      Prod.ext (horient w t) hlegs
    exact congrArg₂ value hp hpos

/-- In the ordinary input slice, a complete leg label may be extended
from this child's word in any way. Its own mass and the joined weight
are independent of labels on the other children. -/
theorem ordinaryPinnedBranchInput_eq_of_childWord
    {D : KernelChart} {r q n : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    {α β : Fin (q + q + n) → JetLeg}
    (hword : α ∘ (a.words i).get = β ∘ (a.words i).get)
    (y : Fin (a.words i).length → JetLeg × Pt) :
    X.ordinaryPinnedBranchInput Y j F κ τ keep a mask c k i α y =
      X.ordinaryPinnedBranchInput Y j F κ τ keep a mask c k i β y := by
  let z := item5CentresForChild a i α y
  let z' := item5CentresForChild a i β y
  let P := if i < k then Y else X
  let H : Hist j := fun u => P.history u.val
  let U := (Item5CenteredState.localState D).component H (P.source j) [] (c i)
  have hlegs : (fun j => (z ((a.words i).get j)).1) = fun j => (z' ((a.words i).get j)).1 := hword
  have hpos : (fun j => (z ((a.words i).get j)).2) = fun j => (z' ((a.words i).get j)).2 := rfl
  have hz : z ∘ (a.words i).get = z' ∘ (a.words i).get :=
    funext fun j => Prod.ext (congrFun hlegs j) (congrFun hpos j)
  have hU := congrArg Prod.snd (item5CenteredChild_eq_of_wordSlots a mask U i hz)
  have hm : X.ordinaryInheritedChildMass Y j F τ keep a mask c k i z =
      X.ordinaryInheritedChildMass Y j F τ keep a mask c k i z' := by
    unfold Item5PrimitivePrefix.ordinaryInheritedChildMass
    dsimp only
    rw [hU, hlegs, hpos]
  unfold Item5PrimitivePrefix.ordinaryPinnedBranchInput
  simp only [hword, ← show z = item5CentresForChild a i α y from rfl,
    ← show z' = item5CentresForChild a i β y from rfl, hm]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
