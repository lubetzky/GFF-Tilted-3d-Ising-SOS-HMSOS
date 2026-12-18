-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedTagProduct
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeBranch

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchChannel
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveSibling

/-! # Original child requests of an unchanged ordinary Wick row -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress

/-- An unchanged empty-word child has the same local and recursive
requests as an untouched sibling evaluated on two copies of the same
prefix. The auxiliary index is different from the child being read. -/
theorem cutoffMass_child_eq_diagonalSibling
    {D : KernelChart} (X : Item5PrimitivePrefix D) {j r q n : ℕ} (hj : j ≠ 0)
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1)) (hik : i ≠ k)
    (z : Fin (q + q + n) → JetLeg × Pt) (F : Item5Cutoff) (τ : ℝ)
    (keep : List (Option ℕ) → Prop) :
    let addr : Item5CenteredUnmarkedAddress a [] :=
      ⟨fun u => u.elim0, h, z ∘ Fin.castAdd n, fun v _ => c v⟩
    let H : Hist j := fun v => X.history v.val
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let site := if j ≠ 0 ∧ subword [] addr.1 i = [] then some j else none
    (Item5ChildRequest.addressList (X.addressRemainder j) (fun _ => .single 0) (fun _ => .single 0)
      site (addr.childRequests (D := D) H (X.source j) mask l x i)).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep) =
      X.ordinaryInheritedChildMass X j F τ keep a mask c k i z := by
  intro addr H l x site
  have hsite : site = some j := by simp [site, hj, subword]
  rw [hsite, ← Item5CenteredAddress.cutoffMass_ordinaryInheritedChild_eq X X rfl h mask c k i z F τ keep,
    ite_eq_right hik]
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let marked := X.addressRemainderChange X j
  let old := X.addressRemainder j
  let slot := addr.childSlot l x i
  let A (v : ℂ) (s : Item5RemainderSlot) (α : ℂ) :=
    [Item5ChildRequest.localTerm v, .oldRemainder s α]
  have hmass (v : ℂ) (s : Item5RemainderSlot) (α : ℂ) :
      (Item5ChildRequest.addressList old (fun _ => .single 0) (fun _ => .single 0)
        (some j) (A v s α)).cutoffMass F w =
      (Item5ChildRequest.addressList old old marked (some j) (A v s α)).cutoffMass F w := by
    simp only [Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
    change (∑ t : Fin 2, _) = ∑ t : Fin 2, _
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  have hc (v : ℂ) (s : Item5RemainderSlot) (α : ℂ) :
      (Item5ChildRequest.addressList old old marked (some j) (A v s α)).cutoffMass F w =
      (Item5ChildRequest.addressList old old marked (some j)
        [.localTerm v, .newRemainder s α]).cutoffMass F w := by
    simp only [Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
    change (∑ t : Fin 2, _) = ∑ t : Fin 2, _
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  have he : addr.withChildLabel k = Item5CenteredAddress.ordinaryInheritedAt h c k z := rfl
  by_cases hi : i < k
  · rw [← he, addr.childRequests_withChildLabel_of_lt k i hi, childRequests]
    exact (hmass _ slot _).trans (hc _ slot _)
  · rw [← he, addr.childRequests_withChildLabel_of_gt k i (lt_of_le_of_ne (le_of_not_gt hi) hik.symm),
      childRequests]
    exact hmass _ slot _

end TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress
