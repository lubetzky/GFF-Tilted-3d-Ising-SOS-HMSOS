-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRootedProducts
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptySibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestSibling
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChildCover
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedInitialPath
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry

/-! # Read untouched empty requests at their field pivot -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5ChildRequest
open Item5RemainderSlot (trimOccurrenceMass)
open Item5BranchPlacementLabel (rootedChildSlot rootedSiblingLocal rootedSiblingFactor placement_fields
  rootedSiblingFactor_eq_zeroAnchor siblingSlotTransport_empty_mass)

variable {D : KernelChart} {r m : ℕ}

/-- The joined cover of an untouched request is the cover of its own
ordered field and source slots. -/
theorem rootedRequestMass_eq_childCover (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (F : Item5Cutoff) (κ τ : ℝ)
    (i : Fin (r + 2)) (keep : List (Option ℕ) → Prop) (u : Pt)
    (a : (rootedRequestFamily X j d pivot v 0 i).Ix) :
    let S := rootedChildSlot d pivot v.geometry i u
    rootedRequestMass X j d pivot v F κ τ i keep u a =
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength
        (wickSpatialSites (infraredScale D.shell j) S.endpointPositions))) *
      trimOccurrenceMass (rootedRequestFamily X j d pivot v u i) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) 1 (rootedRequestEquiv X j d pivot v u i a) := by
  intro S
  let p := (Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v
  let slot := p.geometry.probeSlot
  let addr := (p.fieldAddress d).2
  let Q := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let z := jetKernelOneStepOccurrences addr.2.2.1 slot.legs slot.positions
  let s := infraredScale D.shell j
  have hfields : z = Q.1 := @placement_fields d.pairs d.external m u Q
  have hcover :
      item5ChildSites d.family s (Prod.snd ∘ z) (anchor ∘ slot.word.get) addr.1 i =
        wickSpatialSites s S.endpointPositions := by
    rw [hfields]
    exact item5_rootedBranch_childCover_eq d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 i s
  unfold rootedRequestMass
  exact congrArg (fun V => ENNReal.ofReal (Real.exp (κ * wickSpatialLength V)) * _) hcover

/-- The ordinary empty child can be read at parent anchor zero, occurrence
by occurrence. The local request uses the same shell tag at both anchors. -/
theorem rootedRequestMass_empty_eq_zeroAnchor (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (i : Fin (r + 2))
    (hi : item5AllocationSlots v.2.1 i = [])
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) (u : Pt)
    (a : (rootedRequestFamily X j d pivot v 0 i).Ix) :
    rootedRequestMass X j d pivot v F κ τ i keep u a =
      rootedRequestMass X j d pivot v F κ τ i keep 0 a := by
  let old := X.addressRemainder j
  let zero : Item5RemainderSlot → Item5AddressFamily := fun _ => .single 0
  let Q t := (item5PinnedBranchEquiv d.family pivot v.2.1 t).symm v.2.2.2.2
  let S := rootedChildSlot d pivot v.geometry i
  let H : Hist j := fun k => X.history k.val
  let L := rootedSiblingLocal D H (X.source j) d pivot v.geometry i
  let ζ := rootedSiblingFactor H d pivot v.geometry i
  let site := if j ≠ 0 then some j else none
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let s := infraredScale D.shell j
  have hs (t : Pt) : (S t).word = [] := by
    change ((item5AllocationSlots v.2.1 i).map (v.2.2.2.2.1 i).2).map _ = []
    rw [hi, List.map_nil, List.map_nil]
  have ht (t : Pt) : rootedRequestTable X j d pivot v t i =
      (site, siblingRequests false (S t) (L t) (ζ t)) := by
    change ((if j ≠ 0 ∧ (S t).word = [] then some j else none),
      siblingRequests false (S t) (L t) (ζ t)) = _
    simp only [hs t, eq_self, and_true, site]
  let e (t : Pt) : Unit ⊕ (old (S t)).Ix ≃ (rootedRequestFamily X j d pivot v t i).Ix :=
    siblingTableEquiv old zero zero site false (S t) (L t) (ζ t) (ht t)
  obtain ⟨a, rfl⟩ := (e 0).surjective a
  have hmass (u : Pt) :
      trimOccurrenceMass (rootedRequestFamily X j d pivot v u i) F w 1
          (rootedRequestEquiv X j d pivot v u i (e 0 a)) =
        trimOccurrenceMass (rootedRequestFamily X j d pivot v 0 i) F w 1 (e 0 a) := by
    have hslot : (S 0).translateSources u = S u := (childSlot_translate d pivot v u i).symm
    let T := X.translateRemainder u j
    let E := (T (S 0)).trans (Equiv.cast (congrArg (fun q => (old q).Ix) hslot))
    have hE b : HEq (T (S 0) b) (E b) :=
      (cast_heq (congrArg (fun q => (old q).Ix) hslot) (T (S 0) b)).symm
    have hmap : rootedRequestEquiv X j d pivot v u i (e 0 a) = e u (a.map id E) := by
      have h := translateAddressList_siblingTableEquiv (old := old) (new := zero) (marked := zero)
        T (fun _ => Equiv.refl Unit) (fun _ => Equiv.refl Unit) site site false hslot
        (L 0) (L u) (ζ 0) (ζ u) (ht 0) (ht u)
        (rootedRequest_translated X j d pivot v u i) id E hE a
      have ha : a.map id id = a := by cases a <;> rfl
      rw [ha] at h
      exact h
    rw [hmap]
    refine (trimOccurrenceMass_siblingTableEquiv old zero zero site false (S u) (L u) (ζ u)
      (ht u) F w 1 (a.map id E)).trans ?_
    refine Eq.trans ?_ (trimOccurrenceMass_siblingTableEquiv old zero zero site false
      (S 0) (L 0) (ζ 0) (ht 0) F w 1 a).symm
    cases a with
    | inl =>
      have hQ : (Q u).1 = fun k => (((Q 0).1 k).1, ((Q 0).1 k).2 + u) :=
        funext (item5PinnedBranchEquiv_symm_translate d.family pivot v.2.1 v.2.2.2.2.1
          v.2.2.2.2.2 u).1
      have hL : ‖L u‖ₑ = ‖L 0‖ₑ := by
        unfold L rootedSiblingLocal Item5CenteredState.childPart
        rw [hs u, hs 0]
        change ‖(item5CenteredChild d.family d.mask
            ((Item5CenteredState.localState D).component H (X.source j) [] (v.2.2.2.1 i))
            i (Q u).1).2‖ₑ = ‖(item5CenteredChild d.family d.mask
            ((Item5CenteredState.localState D).component H (X.source j) [] (v.2.2.2.1 i))
            i (Q 0).1).2‖ₑ
        rw [hQ]
        exact item5_ordinaryLocalChild_enorm_translate (D := D) d.family d.mask H (X.source j)
          (v.2.2.2.1 i) i (Q 0).1 u
      change 1 * (addressFamily old zero zero site (.localTerm (L u))).cutoffMass F w =
        1 * (addressFamily old zero zero site (.localTerm (L 0))).cutoffMass F w
      unfold site
      split <;> simp only [addressFamily, Item5AddressFamily.cutoffMass, Item5AddressFamily.single,
        Item5AddressFamily.atOrdinaryEndpoint, Fintype.sum_unique, hL]
    | inr a =>
      have hζ : ζ u = ζ 0 := rootedSiblingFactor_eq_zeroAnchor H d pivot v.geometry i u
      have ha := siblingSlotTransport_empty_mass X X j false (hs 0) u F τ keep 1 a
      have hcast := Item5CenteredAddress.occurrenceMass_cast (congrArg old hslot) F w 1 (T (S 0) a)
      change ‖ζ u‖ₑ * trimOccurrenceMass (old (S u)) F w 1 (E a) =
        ‖ζ 0‖ₑ * trimOccurrenceMass (old (S 0)) F w 1 a
      rw [hζ]
      exact congrArg (‖ζ 0‖ₑ * ·) (hcast.symm.trans ha)
  have hslot : (S 0).translateSources u = S u := (childSlot_translate d pivot v u i).symm
  have hlength (p : Item5RemainderSlot) (hp : p.word = []) :
      wickSpatialLength (wickSpatialSites s (p.translateSources u).endpointPositions) =
        wickSpatialLength (wickSpatialSites s p.endpointPositions) := by
    rcases p with ⟨e, n, l, x⟩
    change e = [] at hp
    subst e
    change wickSpatialLength (wickSpatialSites s
      (⟨[], n, l, fun k => x k + u⟩ : Item5RemainderSlot).endpointPositions) =
      wickSpatialLength (wickSpatialSites s (⟨[], n, l, x⟩ : Item5RemainderSlot).endpointPositions)
    rw [Item5RemainderSlot.endpointPositions_nil, Item5RemainderSlot.endpointPositions_nil]
    exact wickSpatialLength_sites_translate s x u
  have hcover := (congrArg (fun S : Item5RemainderSlot =>
    wickSpatialLength (wickSpatialSites s S.endpointPositions)) hslot).symm.trans
      (hlength (S 0) (hs 0))
  have hrow := rootedRequestMass_eq_childCover X j d pivot v F κ τ i keep u (e 0 a)
  have hzero := rootedRequestMass_eq_childCover X j d pivot v F κ τ i keep 0 (e 0 a)
  exact hrow.trans ((congrArg₂ (· * ·)
    (congrArg (fun V => ENNReal.ofReal (Real.exp (κ * V))) hcover)
    ((hmass u).trans (hmass 0).symm)).trans hzero.symm)

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
