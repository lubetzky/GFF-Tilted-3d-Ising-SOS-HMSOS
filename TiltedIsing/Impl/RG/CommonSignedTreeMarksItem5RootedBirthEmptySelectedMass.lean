-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySelected
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyRequestEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthVanishing
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChildCover
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchSiblingMass

/-! # The fixed-label mass of the empty selected birth -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest

/-- On the original cutoff the empty selected child has a single
signed local difference and the old predecessor multiplied by the
difference of the field normalizers. The tag restriction acts on the
actual local site and on the original predecessor occurrences. -/
theorem rootedRequestMass_emptyBirthSelected_env_of_originalCutoff
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hi : item5AllocationSlots v.2.1 k = [])
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    (e : ENNReal) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let s := infraredScale D.shell j
    let S := rootedChildSlot d pivot v k 0
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let localDiff := rootedSiblingLocal D K (Y.source j) d pivot v k 0 -
      rootedSiblingLocal D H (X.source j) d pivot v k 0
    let ratioDiff := rootedSiblingFactor K d pivot v k 0 - rootedSiblingFactor H d pivot v k 0
    let cover := ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions)))
    Env (fun u p => e * rootedRequestMass X Y j d pivot v F κ τ k keep u p)
      (e * cover * ((if keep [] then ‖localDiff‖ₑ else 0) +
        ‖ratioDiff‖ₑ * (X.addressRemainder j S).cutoffMass F w)) := by
  intro X Y H K s S w localDiff ratioDiff cover
  refine ⟨fun p => e * rootedRequestMass X Y j d pivot v F κ τ k keep 0 p, ?_, ?_⟩
  · intro u p
    exact (congrArg (e * ·) (rootedRequestMass_emptyBirthSelected_eq_zeroAnchor P Q j
      d pivot v k hk hi F κ τ keep u p)).le
  · let old := X.addressRemainder j
    let new := Y.addressRemainder j
    let marked := X.addressRemainderChange Y j
    let ν := rootedSiblingFactor K d pivot v k 0
    let A : List Item5ChildRequest := [.localTerm localDiff, .oldRemainder S ratioDiff, .markedRemainder S ν]
    have hr : rootedRequest X Y j d pivot v 0 k = (none, A) :=
      rootedRequest_eq_birthChild X Y j d pivot v 0 k hk
    have hz : (marked S).cutoffMass F w = 0 := by
      have hv (p : (marked S).Ix) : (marked S).coefficient p = 0 :=
        P.coefficient_addressRemainderChange_eq_zero_at_birth Q j S p
      simp only [Item5AddressFamily.cutoffMass, hv, enorm_zero, zero_mul, Finset.sum_const_zero]
    have hcut : (rootedRequestFamily X Y j d pivot v 0 k).cutoffMass F w =
        (if keep [] then ‖localDiff‖ₑ else 0) + ‖ratioDiff‖ₑ * (old S).cutoffMass F w := by
      unfold rootedRequestFamily
      rw [hr, addressList, Item5AddressFamily.cutoffMass_bind]
      change (∑ i : Fin 3, (addressFamily old new marked none (A.get i)).cutoffMass F w) = _
      have h₀ : A.get 0 = .localTerm localDiff := rfl
      have h₁ : A.get 1 = .oldRemainder S ratioDiff := rfl
      have h₂ : A.get 2 = .markedRemainder S ν := rfl
      have hL := Item5CenteredAddress.cutoffMass_localRequest_eq (D := D) old new marked
        none localDiff F τ keep
      change (Item5AddressFamily.single localDiff).cutoffMass F w =
        (if keep [] then ‖localDiff‖ₑ else 0) at hL
      rw [Fin.sum_univ_three, h₀, h₁, h₂]
      simpa only [addressFamily, Item5AddressFamily.cutoffMass_scale, hz, mul_zero, add_zero] using
        congrArg (fun a => a + ‖ratioDiff‖ₑ * (old S).cutoffMass F w) hL
    let p := (item5PinnedBranchEquiv d.family pivot v.2.1 0).symm v.2.2.2.2
    let addr := item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
    have hc : item5ChildSites d.family s (Prod.snd ∘ p.1)
        (anchor ∘ (List.ofFn p.2.val).get) addr.1 k = wickSpatialSites s S.endpointPositions :=
      item5_rootedBranch_childCover_eq d.family pivot v.2.1 0 v.2.2.2.2.1 v.2.2.2.2.2 k s
    have hcover := congrArg (fun sites => ENNReal.ofReal (Real.exp (κ * wickSpatialLength sites))) hc
    have hrow := rootedRequestMass_tsum_eq_cutoffMass X Y j d pivot v F κ τ k keep 0
    have hmass := hrow.trans (congrArg₂ (· * ·) hcover hcut)
    rw [ENNReal.tsum_mul_left, hmass, mul_assoc]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
