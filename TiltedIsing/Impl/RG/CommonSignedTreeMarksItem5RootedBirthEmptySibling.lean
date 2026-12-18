-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestTable

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptySibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor

/-! # Empty chronological siblings on the original birth cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest Item5RemainderSlot

/-- Each occurrence in the untouched empty child has the same mass
after moving the parent anchor. The local request keeps its original
endpoint tag and the recursive request is re-anchored occurrence by
occurrence. This holds on the actual table, including sine slope inputs. -/
theorem emptyBirthSibling_trimOccurrenceMass_eq_zeroAnchor
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k i : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hik : i ≠ k)
    (hi : item5AllocationSlots v.2.1 i = [])
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) (W : ENNReal) (u : Pt)
    (a : (rootedRequestFamily X Y j d pivot v 0 i).Ix) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    trimOccurrenceMass (rootedRequestFamily X Y j d pivot v u i) F w W
      (rootedRequestEquiv X Y j d pivot v u i a) =
        trimOccurrenceMass (rootedRequestFamily X Y j d pivot v 0 i) F w W a := by
  intro w
  let old := X.addressRemainder j
  let new := Y.addressRemainder j
  let changed := X.addressRemainderChange Y j
  let side := decide (i < k)
  let P := siblingSide old new side
  let Q t := (item5PinnedBranchEquiv d.family pivot v.2.1 t).symm v.2.2.2.2
  let R t := rootedRequest X Y j d pivot v t i
  let S := rootedChildSlot d pivot v i
  let Z := if i < k then Y else X
  let H : Hist j := fun k => Z.history k.val
  let L := rootedSiblingLocal D H (Z.source j) d pivot v i
  let ζ := rootedSiblingFactor H d pivot v i
  let site := if j ≠ 0 then some j else none
  have hs (t : Pt) : (S t).word = [] := by
    change ((item5AllocationSlots v.2.1 i).map (v.2.2.2.2.1 i).2).map _ = []
    rw [hi, List.map_nil, List.map_nil]
  have hslot : (S 0).translateSources u = S u :=
    item5RootedBranchChildRequest_restore d.family pivot v.2.1 v.2.2.2.2.1 v.2.2.2.2.2 i u
  have ht (t : Pt) : R t = (site, siblingRequests side (S t) (L t) (ζ t)) := by
    have h := rootedRequest_eq_birthSibling X Y j d pivot v t k i hk hik
    refine h.trans ?_
    have hsite : (if j ≠ 0 ∧ (S t).word = [] then some j else none) = site := by
      unfold site
      by_cases hj : j ≠ 0
      · exact (ite_eq_left ⟨hj, hs t⟩).trans (ite_eq_left hj).symm
      · exact (ite_eq_right (fun h => hj h.1)).trans (ite_eq_right hj).symm
    exact congrArg (fun tag => (tag, siblingRequests side (S t) (L t) (ζ t))) hsite
  let T := siblingSlotTransport (X.translateRemainder u j) (Y.translateRemainder u j) side
  let E := (T (S 0)).trans (Equiv.cast (congrArg (fun q => (P q).Ix) hslot))
  let e t := siblingTableEquiv old new changed site side (S t) (L t) (ζ t) (ht t)
  obtain ⟨a, rfl⟩ := (e 0).surjective a
  have hE b : HEq (T (S 0) b) (E b) :=
    (cast_heq (congrArg (fun q => (P q).Ix) hslot) (T (S 0) b)).symm
  have hmap : rootedRequestEquiv X Y j d pivot v u i (e 0 a) = e u (a.map id E) := by
    have he : a.map id id = a := by cases a <;> rfl
    have h := translateAddressList_siblingTableEquiv (X.translateRemainder u j) (Y.translateRemainder u j)
      (X.translateRemainderChange Y u j) site site side hslot (L 0) (L u) (ζ 0) (ζ u)
      (ht 0) (ht u) (rootedRequest_translated X Y j d pivot v u i) id E hE a
    rw [he] at h
    exact h
  rw [hmap]
  refine (trimOccurrenceMass_siblingTableEquiv old new changed site side (S u) (L u) (ζ u)
    (ht u) F w W (a.map id E)).trans ?_
  refine Eq.trans ?_ (trimOccurrenceMass_siblingTableEquiv old new changed site side (S 0) (L 0) (ζ 0)
    (ht 0) F w W a).symm
  cases a with
  | inl a =>
    have hQ : (Q u).1 = fun k => (((Q 0).1 k).1, ((Q 0).1 k).2 + u) :=
      funext (item5PinnedBranchEquiv_symm_translate d.family pivot v.2.1 v.2.2.2.2.1
        v.2.2.2.2.2 u).1
    have hL : ‖L u‖ₑ = ‖L 0‖ₑ := by
      unfold L rootedSiblingLocal Item5CenteredState.childPart
      rw [hs u, hs 0]
      change ‖(item5CenteredChild d.family d.mask
          ((Item5CenteredState.localState D).component H (Z.source j) [] (v.2.2.2.1.1 i)) i (Q u).1).2‖ₑ =
        ‖(item5CenteredChild d.family d.mask
          ((Item5CenteredState.localState D).component H (Z.source j) [] (v.2.2.2.1.1 i)) i (Q 0).1).2‖ₑ
      rw [hQ]
      exact item5_ordinaryLocalChild_enorm_translate (D := D) d.family d.mask H (Z.source j)
        (v.2.2.2.1.1 i) i (Q 0).1 u
    change W * (addressFamily old new changed site (.localTerm (L u))).cutoffMass F w =
      W * (addressFamily old new changed site (.localTerm (L 0))).cutoffMass F w
    unfold site
    split <;> simp only [addressFamily, Item5AddressFamily.cutoffMass, Item5AddressFamily.single,
      Item5AddressFamily.atOrdinaryEndpoint, Fintype.sum_unique, hL]
  | inr a =>
    have hζ : ζ u = ζ 0 := rootedSiblingFactor_eq_zeroAnchor H d pivot v i u
    have ha := siblingSlotTransport_empty_mass X Y j side (hs 0) u F τ keep W a
    have hcast := Item5CenteredAddress.occurrenceMass_cast (congrArg P hslot) F w W (T (S 0) a)
    change ‖ζ u‖ₑ * trimOccurrenceMass (P (S u)) F w W (E a) =
      ‖ζ 0‖ₑ * trimOccurrenceMass (P (S 0)) F w W a
    rw [hζ]
    exact congrArg (‖ζ 0‖ₑ * ·) (hcast.symm.trans ha)

/-- The full empty sibling occurrence mass, including the joined spatial
cover, can be read at parent anchor zero. -/
theorem rootedRequestMass_emptyBirthSibling_eq_zeroAnchor
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k i : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hik : i ≠ k)
    (hi : item5AllocationSlots v.2.1 i = [])
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) (u : Pt)
    (a : (rootedRequestFamily X Y j d pivot v 0 i).Ix) :
    rootedRequestMass X Y j d pivot v F κ τ i keep u a =
      rootedRequestMass X Y j d pivot v F κ τ i keep 0 a := by
  apply rootedRequestMass_eq_zeroAnchor_of_empty X Y j d pivot v i hi F κ τ keep u a
  exact (emptyBirthSibling_trimOccurrenceMass_eq_zeroAnchor X Y j d pivot v k i
    hk hik hi F τ keep 1 u a).trans (emptyBirthSibling_trimOccurrenceMass_eq_zeroAnchor
      X Y j d pivot v k i hk hik hi F τ keep 1 0 a).symm

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
