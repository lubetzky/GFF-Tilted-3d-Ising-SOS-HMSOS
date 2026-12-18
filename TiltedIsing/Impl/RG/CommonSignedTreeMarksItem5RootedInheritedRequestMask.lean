-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyRequestEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChildActivity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestCurrent
import Mathlib.Tactic

/-! # Child color masks on the original inherited requests -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5CenteredAddress (unaryInheritedRequests)
open Item5ChildRequest

/-- A failed child color mask kills every inherited request occurrence,
including the local term of an untouched sibling. The zero test reads
only the relative ordered child label. -/
theorem rootedRequestMass_eq_zero_of_inheritedMask
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (i k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hh : X.history j = Y.history j)
    (hΓ : X.source j = Y.source j)
    (hm : ¬d.mask i (Prod.fst ∘ (v.2.2.2.2.1 i).1.val))
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    (u : Pt) (a : (rootedRequestFamily X Y j d pivot v 0 i).Ix) :
    rootedRequestMass X Y j d pivot v F κ τ i keep u a = 0 := by
  let S := rootedChildSlot d pivot v i u
  let H : Hist j := fun j => X.history j.val
  let old := X.addressRemainder j
  let new := Y.addressRemainder j
  let marked := X.addressRemainderChange Y j
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  have hmS : ¬d.mask i S.legs := hm
  have hζ : rootedSiblingFactor H d pivot v i u = 0 := by
    unfold rootedSiblingFactor
    exact ite_eq_right (fun h => hmS h.2)
  have hmask : ¬d.mask i (Prod.fst ∘ p.1 ∘ (d.family.words i).get) := by
    have heq : item5PinnedBranchChildRequest d.family v.2.1 p i = S :=
      item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 i
    have ho {p q : Item5RemainderSlot} (he : p = q) : HEq p.legs q.legs := by cases he; rfl
    have hl := ho heq
    have he : (Prod.fst ∘ p.1 ∘ (d.family.words i).get) = S.legs := eq_of_heq hl
    exact fun hb => hmS (he ▸ hb)
  have hL : rootedSiblingLocal D H (X.source j) d pivot v i u = 0 :=
    Item5PrimitivePrefix.centeredChild_coeff_eq_zero_of_not_mask d.family d.mask _ i p.1 hmask
  let A (q : Option ℕ × List Item5ChildRequest) := addressList old new marked q.1 q.2
  have hzero (site : Option ℕ) :
      (addressFamily old new marked site (.localTerm 0)).cutoffMass F w = 0 := by
    cases site <;> simp [addressFamily, Item5AddressFamily.cutoffMass,
      Item5AddressFamily.single, Item5AddressFamily.atOrdinaryEndpoint]
  have hscaled (B : Item5AddressFamily) : (B.scale 0).cutoffMass F w = 0 := by
    simp only [Item5AddressFamily.cutoffMass_scale, enorm_zero, zero_mul]
  have hold (site : Option ℕ) : (addressFamily old new marked site (.oldRemainder S 0)).cutoffMass F w = 0 := by
    cases site <;> exact hscaled (old S)
  have hnew (site : Option ℕ) : (addressFamily old new marked site (.newRemainder S 0)).cutoffMass F w = 0 := by
    cases site <;> exact hscaled (new S)
  have hlist (site : Option ℕ) (R : List Item5ChildRequest)
      (hR : ∀ j, (addressFamily old new marked site (R.get j)).cutoffMass F w = 0) :
      (addressList old new marked site R).cutoffMass F w = 0 := by
    rw [addressList, Item5AddressFamily.cutoffMass_bind]
    exact Finset.sum_eq_zero fun j _ => hR j
  have hcut : (rootedRequestFamily X Y j d pivot v u i).cutoffMass F w = 0 := by
    by_cases hi : i = k
    · subst i
      have hr : rootedRequest X Y j d pivot v u k =
          (none, unaryInheritedRequests (rootedChildSlot d pivot v k u)
            (rootedSiblingFactor H d pivot v k u)) :=
        rootedRequest_eq_inheritedMarked_of_current X Y j d pivot v u k hk hh hΓ
      change (A (rootedRequest X Y j d pivot v u k)).cutoffMass F w = 0
      rw [hr, hζ]
      apply hlist
      intro j
      fin_cases j
      · exact hzero _
      · exact hscaled (old (rootedChildSlot d pivot v k u))
      · exact hscaled (marked (rootedChildSlot d pivot v k u))
    · have hr : rootedRequest X Y j d pivot v u i =
          (if j ≠ 0 ∧ S.word = [] then some j else none,
            siblingRequests (decide (i < k)) S
              (rootedSiblingLocal D H (X.source j) d pivot v i u) (rootedSiblingFactor H d pivot v i u)) :=
        rootedRequest_eq_inheritedSibling_of_current X Y j d pivot v u k i hk hi hh hΓ
      change (A (rootedRequest X Y j d pivot v u i)).cutoffMass F w = 0
      rw [hr, hζ, hL]
      change (addressList old new marked _ (siblingRequests (decide (i < k)) S 0 0)).cutoffMass F w = 0
      cases decide (i < k) with
      | false =>
        apply hlist
        intro j
        fin_cases j
        · exact hzero _
        · exact hold _
      | true =>
        apply hlist
        intro j
        fin_cases j
        · exact hzero _
        · exact hnew _
  have hsum := rootedRequestMass_tsum_eq_cutoffMass X Y j d pivot v F κ τ i keep u
  have hs : (∑' a, rootedRequestMass X Y j d pivot v F κ τ i keep u a) = 0 := by
    refine hsum.trans ?_
    rw [hcut, mul_zero]
  exact le_antisymm ((ENNReal.le_tsum a).trans_eq hs) zero_le

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
