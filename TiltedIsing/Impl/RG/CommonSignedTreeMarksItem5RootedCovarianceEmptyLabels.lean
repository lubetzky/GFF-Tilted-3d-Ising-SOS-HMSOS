-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceEmptyTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelBudget

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressChildren
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestAssembly
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestSibling

/-! # Empty child label bounds for covariance births on positive shells -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest

/-- The actual covariance child cutoff sum equals the untouched sibling
sum on the diagonal new prefix. Both sums retain the same local site,
recursive coefficient and joined cover. -/
theorem rootedRequestMass_covariance_tsum_eq_diagonalSibling
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
    (mark : Fin h.1.val.toList.length ⊕
      (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length)))
    (k i : Fin (r + 2)) (hik : i ≠ k)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) (u : Pt) :
    let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
    let v' : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
    (∑' a, rootedRequestMass X Y j d pivot v F κ τ i keep u a) =
      ∑' a, rootedRequestMass Y Y j d pivot v' F κ τ i keep u a := by
  intro v v'
  let H : Hist j := fun k => Y.history k.val
  let S := rootedChildSlot d pivot v i u
  let L := rootedSiblingLocal D H (Y.source j) d pivot v i u
  let ζ := rootedSiblingFactor H d pivot v i u
  let site := if j ≠ 0 ∧ S.word = [] then some j else none
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  have hv := rootedRequest_eq_covariance X Y j d pivot v u i mark rfl
  have hv' := rootedRequest_eq_inheritedSibling_of_current Y Y j d pivot v' u k i
    rfl hik rfl rfl
  have join (side : Bool) :
      (addressList (Y.addressRemainder j) (Y.addressRemainder j)
        (Y.addressRemainderChange Y j) site (siblingRequests side S L ζ)).cutoffMass F w =
      (addressList (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) site (siblingRequests true S L ζ)).cutoffMass F w := by
    rw [addressList, addressList, Item5AddressFamily.cutoffMass_bind,
      Item5AddressFamily.cutoffMass_bind]
    change (∑ q : Fin 2, (addressFamily (Y.addressRemainder j) (Y.addressRemainder j)
      (Y.addressRemainderChange Y j) site ((siblingRequests side S L ζ).get q)).cutoffMass F w) =
      ∑ q : Fin 2, (addressFamily (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) site ((siblingRequests true S L ζ).get q)).cutoffMass F w
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    cases side <;> cases site <;> rfl
  have hc :
      (rootedRequestFamily X Y j d pivot v u i).cutoffMass F w =
        (rootedRequestFamily Y Y j d pivot v' u i).cutoffMass F w := by
    unfold rootedRequestFamily
    rw [hv, hv']
    exact (join (decide (i < k))).symm
  have hrow := rootedRequestMass_tsum_eq_cutoffMass X Y j d pivot v F κ τ i keep u
  have hrow' := rootedRequestMass_tsum_eq_cutoffMass Y Y j d pivot v' F κ τ i keep u
  exact hrow.trans ((congrArg (_ * ·) hc).trans hrow'.symm)

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
