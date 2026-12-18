-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedCutoff

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedSourceChannel
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent

/-! # The selected inherited child of the original vacuum cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

variable {D : KernelChart}

private theorem legs_heq_of_slot_eq {p q : Item5RemainderSlot} (h : p = q) :
    HEq p.legs q.legs := h ▸ HEq.rfl

/-- At an inherited switch the selected child of an actual vacuum row
reads the marked predecessor on the same cutoff and at the translated
child query. Its local and normalization variations vanish on the common
current history. This includes the empty-source child and arity one. -/
theorem childMass_inheritedSelected_eq_of_current {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (k : Fin (r + 1))
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (hH : Y.history j = X.history j)
    (hΓ : Y.source j = X.source j)
    (u : Pt) (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x k
    let H : Hist j := fun i => X.history i.val
    let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites (infraredScale D.shell j) S.endpointPositions)))
    childMass X Y j d u v F κ τ k keep =
      W * (if c k = .regular ∧ d.mask k S.legs then
        ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
          (X.addressRemainderChange Y j S).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep)
        else 0) := by
  intro v S H W
  let out := (item5VacuumRootedLabelEquiv d u).symm v
  let l (k : _) : JetLeg := (Fin.cast d.vacuum k).elim0
  let f (k : _) : Pt := (Fin.cast d.vacuum k).elim0
  let s := infraredScale D.shell j
  let e := (item5VacuumPinnedWord out.1).1 :: (item5VacuumPinnedWord out.1).2
  let pos := jetKernelOneStepOccurrences out.2.2.2.1 l f
  let Q := out.2.childSlot l f k
  let weight := Item5AddressFamily.allSegmentsWeight D τ keep
  have hslot : Q = S := item5VacuumRootedLabelEquiv_symm_childSlot d u v k
  have hmark : out.2.2.2.2.2 = .inl k := rfl
  have hcomp : out.2.2.2.2.1 k (Finset.mem_univ k) = c k := rfl
  have hsites : item5ChildSites d.family s (Prod.snd ∘ pos) (anchor ∘ e.get) out.2.1 k =
      wickSpatialSites s S.endpointPositions := by
    calc
      _ = wickSpatialSites s Q.endpointPositions :=
        item5_childSites_eq_subword d.family s (Prod.snd ∘ pos) e out.2.1 k
      _ = _ := congrArg (fun R : Item5RemainderSlot => wickSpatialSites s R.endpointPositions) hslot
  let parentCover := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (item5ChildSites d.family s (Prod.snd ∘ pos) (anchor ∘ e.get) out.2.1 k)))
  have hW : parentCover = W := by
    unfold parentCover W
    rw [hsites]
  have hrequest := out.2.cutoffMass_inheritedChild_eq (D := D) H (X.source j) d.mask l f k
    hmark (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j) F weight
  dsimp only at hrequest
  change (Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
    (X.addressRemainderChange Y j) none (out.2.childRequests (D := D)
      H H (X.source j) (X.source j) d.mask l f k)).cutoffMass F weight =
    (if out.2.2.2.2.1 k (Finset.mem_univ k) = .regular ∧ d.mask k Q.legs then
      ‖(1 + KernelChart.z H)⁻¹ ^ (Q.degree / 2)‖ₑ *
        (X.addressRemainderChange Y j Q).cutoffMass F weight else 0) at hrequest
  have hlegs : Q.legs = S.legs := eq_of_heq (legs_heq_of_slot_eq hslot)
  have hdegree : Q.degree = S.degree := congrArg Item5RemainderSlot.degree hslot
  have hA : X.addressRemainderChange Y j Q = X.addressRemainderChange Y j S :=
    congrArg (X.addressRemainderChange Y j) hslot
  rw [hcomp, hlegs, hdegree, hA] at hrequest
  unfold childMass
  dsimp only
  change parentCover * _ = _
  rw [hW]
  apply congrArg (W * ·)
  let H' : Hist j := fun i => Y.history i.val
  have hH' : H (Fin.last j) = H' (Fin.last j) := hH.symm
  have hrequests : out.2.childRequests (D := D) H H' (X.source j) (Y.source j) d.mask l f k =
      out.2.childRequests (D := D) H H (X.source j) (X.source j) d.mask l f k := by
    rw [hΓ]
    exact out.2.childRequests_eq_of_last (D := D) H H' hH' (X.source j) d.mask l f k
  let picked : Bool := match out.2.2.2.2.2 with
    | .inl i => decide (k = i)
    | .inr _ => false
  let site := if j ≠ 0 ∧ subword e out.2.1 k = [] ∧ picked = false then some j else none
  have hsite : site = none := by
    simp only [site, picked, hmark, decide_true, Bool.true_eq_false, and_false, ite_false]
  let evaluate (site : Option ℕ) (requests : List Item5ChildRequest) :=
    (Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) site requests).cutoffMass F weight
  have he := congrArg₂ evaluate hsite hrequests
  exact he.trans hrequest

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
