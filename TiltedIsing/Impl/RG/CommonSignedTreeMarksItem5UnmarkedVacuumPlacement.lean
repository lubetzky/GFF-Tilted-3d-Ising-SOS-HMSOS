-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCutoffMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChannelSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchChannel

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCutoffMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedAddressMass
import Mathlib.Tactic

/-! # Rooted coordinates for the one-sided production scalar -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- A one-sided vacuum label in coordinates rooted at the owner of the
first source. Child slots, component choices and the complete Wick
history are retained at every arity. -/
abbrev Item5UnmarkedVacuumRootedLabel {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (m : ℕ) :=
  Σ owner : Fin (m + 1) → Fin (r + 1), (ChannelIx d.family × (Fin (r + 1) → Item5InputComponent)) ×
    (((i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i) ×
      {x : Fin (r + 1) → Pt // x (owner 0) = 0})

/-- Group the unmarked channel and component choices ahead of their placements. -/
@[expose] def item5UnmarkedVacuumGroupEquiv {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) :
    (Σ p : Item5PinnedSources m u, Item5VacuumColor.Label ⟨r, d⟩ (item5VacuumPinnedWord p)) ≃
    (Σ _owner : Fin (m + 1) → Fin (r + 1),
      (ChannelIx d.family × (Fin (r + 1) → Item5InputComponent)) ×
        ((Fin (vacuumPairs d + vacuumPairs d) → JetLeg × Pt) × Item5PinnedSources m u)) where
  toFun v :=
    ⟨item5VacuumPinnedOwnerEquiv v.1 v.2.1,
      ⟨v.2.2.1, fun i => v.2.2.2.2 i (Finset.mem_univ i)⟩, v.2.2.2.1, v.1⟩
  invFun v :=
    ⟨v.2.2.2, (item5VacuumPinnedOwnerEquiv v.2.2.2).symm v.1,
      v.2.1.1, v.2.2.1, fun i _ => v.2.1.2 i⟩
  left_inv := by
    rintro ⟨p, owner, h, centers, c⟩
    change (⟨p, (item5VacuumPinnedOwnerEquiv p).symm (item5VacuumPinnedOwnerEquiv p owner),
      h, centers, fun i _ => c i (Finset.mem_univ i)⟩ :
      Σ p : Item5PinnedSources m u, Item5VacuumColor.Label ⟨r, d⟩ (item5VacuumPinnedWord p)) = _
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨owner, ⟨h, c⟩, centers, p⟩
    change (⟨item5VacuumPinnedOwnerEquiv p ((item5VacuumPinnedOwnerEquiv p).symm owner),
      ⟨h, c⟩, centers, p⟩ :
      Σ _owner : Fin (m + 1) → Fin (r + 1),
        (ChannelIx d.family × (Fin (r + 1) → Item5InputComponent)) ×
          ((Fin (vacuumPairs d + vacuumPairs d) → JetLeg × Pt) × Item5PinnedSources m u)) = _
    rw [Equiv.apply_symm_apply]

/-- Reindex the original unmarked complete vacuum labels at a pinned
source. The reindexing preserves ordered word multiplicities. -/
@[expose] noncomputable def item5UnmarkedVacuumRootedLabelEquiv {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) :
    (Σ p : Item5PinnedSources m u, Item5VacuumColor.Label ⟨r, d⟩ (item5VacuumPinnedWord p)) ≃
      Item5UnmarkedVacuumRootedLabel d m :=
  (item5UnmarkedVacuumGroupEquiv d u).trans
    (Equiv.sigmaCongrRight fun owner =>
      Equiv.prodCongr (Equiv.refl _) (d.vacuumPinnedPlacementEquiv owner u))

/-- Restoring an unmarked vacuum label gives the same complete
placement used for the pinned branch integration. -/
theorem item5UnmarkedVacuumRootedLabelEquiv_symm_complete {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt) (v : Item5UnmarkedVacuumRootedLabel d m) :
    let a := (item5UnmarkedVacuumRootedLabelEquiv d u).symm v
    (jetKernelOneStepOccurrences a.2.2.2.1 (fun k => (Fin.cast d.vacuum k).elim0)
      (fun k => (Fin.cast d.vacuum k).elim0), a.1) =
      (item5PinnedBranchEquiv d.family d.vacuumPivot v.1 u).symm v.2.2 := by
  rcases v with ⟨owner, info, z, x⟩
  exact d.vacuumPinnedPlacementEquiv_symm_complete owner u z x

/-- Restoring a vacuum label commutes with attaching an auxiliary child
index for the channel estimate. Its original requested coefficients do
not depend on this auxiliary index. -/
theorem item5UnmarkedVacuumRootedLabelEquiv_symm_withChildLabel {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt)
    (v : Item5UnmarkedVacuumRootedLabel d m) (k : Fin (r + 1)) :
    let a := (item5UnmarkedVacuumRootedLabelEquiv d u).symm v
    let marked : Item5VacuumRootedLabel d m := ⟨v.1, ⟨v.2.1.1, v.2.1.2, .inl k⟩, v.2.2⟩
    (⟨a.1, a.2.withChildLabel k⟩ :
      Σ p : Item5PinnedSources m u, Item5CenteredAddress d.family
        ((item5VacuumPinnedWord p).1 :: (item5VacuumPinnedWord p).2)) =
      (item5VacuumRootedLabelEquiv d u).symm marked := by
  rcases v with ⟨owner, ⟨h, c⟩, z, x⟩
  rfl

/-- Each unmarked child reads its original slot at the freely moving
child anchor, for any allocation and any arity. -/
theorem item5UnmarkedVacuumRootedLabelEquiv_symm_childSlot {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt)
    (v : Item5UnmarkedVacuumRootedLabel d m) (i : Fin (r + 1)) :
    let a := (item5UnmarkedVacuumRootedLabelEquiv d u).symm v
    a.2.childSlot (fun k => (Fin.cast d.vacuum k).elim0)
      (fun k => (Fin.cast d.vacuum k).elim0) i =
      item5RootedBranchChildRequest d.family d.vacuumPivot v.1 u v.2.2.1 v.2.2.2 i := by
  intro a
  let v' : Item5VacuumRootedLabel d m := ⟨v.1, ⟨v.2.1.1, v.2.1.2, .inl 0⟩, v.2.2⟩
  let f (w : Σ p : Item5PinnedSources m u,
        Item5CenteredAddress d.family ((item5VacuumPinnedWord p).1 :: (item5VacuumPinnedWord p).2)) :=
    w.2.childSlot (fun k => (Fin.cast d.vacuum k).elim0) (fun k => (Fin.cast d.vacuum k).elim0) i
  have ha : f ⟨a.1, a.2.withChildLabel 0⟩ = f ((item5VacuumRootedLabelEquiv d u).symm v') :=
    congrArg f (item5UnmarkedVacuumRootedLabelEquiv_symm_withChildLabel d u v 0)
  exact ha.trans (item5VacuumRootedLabelEquiv_symm_childSlot d u v' i)

/-- The complete unmarked parent modulus agrees with the same-tree
parent mass at identical primitive data. The auxiliary child index is
arbitrary and the sine displacement sum remains signed. -/
theorem Item5PrimitivePrefix.vacuumLabelRows_rooted_wickFactor_enorm_eq {D : KernelChart}
    (B : Item5PrimitivePrefix D) (j : ℕ) {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt)
    (v : Item5UnmarkedVacuumRootedLabel d m) (k : Fin (r + 1)) :
    let a := (item5UnmarkedVacuumRootedLabelEquiv d u).symm v
    let v' : Item5VacuumRootedLabel d m := ⟨v.1, ⟨v.2.1.1, v.2.1.2, .inl k⟩, v.2.2⟩
    ‖a.2.wickFactor (D := D) (fun i : Fin (j + 1) => B.history i.val)
      (B.source j) d.mask (B.paired j).value (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)‖ₑ =
      Item5VacuumRootedLabel.parentMass B B j d u v' 0 := by
  intro a v'
  let H : Hist j := fun i => B.history i.val
  let l (i : _) : JetLeg := (Fin.cast d.vacuum i).elim0
  let x (i : _) : Pt := (Fin.cast d.vacuum i).elim0
  have hwick := a.2.wickFactor_withChildLabel (D := D) k H (B.source j) d.mask (B.paired j).value l x
  let f (w : Σ p : Item5PinnedSources m u,
        Item5CenteredAddress d.family ((item5VacuumPinnedWord p).1 :: (item5VacuumPinnedWord p).2)) :=
    w.2.wickFactor (D := D) H H (B.source j) (B.source j) d.mask
      (B.paired j).value (B.paired j).value l x
  have ha : f ⟨a.1, a.2.withChildLabel k⟩ = f ((item5VacuumRootedLabelEquiv d u).symm v') :=
    congrArg f (item5UnmarkedVacuumRootedLabelEquiv_symm_withChildLabel d u v k)
  have h := congrArg enorm (hwick.symm.trans ha)
  simp only [Item5VacuumRootedLabel.parentMass, zero_mul, Real.exp_zero, Finset.prod_const_one,
    mul_one, ofReal_norm]
  exact h

/-- The complete signed Wick factor of an original unmarked vacuum label
is taken in absolute value once. Its recursive occurrences then
contribute the exact product of child cutoff masses. -/
theorem Item5PrimitivePrefix.vacuumLabelRows_cutoffMass_eq_product {D : KernelChart}
    (B : Item5PrimitivePrefix D) (j : ℕ) (e : PosWord) (d : Item5VacuumColor)
    (a : d.Label e) (F : Item5Cutoff) :
    let H : Hist j := fun i => B.history i.val
    let l (i : _) : JetLeg := (Fin.cast d.2.vacuum i).elim0
    let x (i : _) : Pt := (Fin.cast d.2.vacuum i).elim0
    (B.vacuumLabelRows j e d a).cutoffMass F (fun _ _ _ => 1) =
      ‖a.wickFactor (D := D) H (B.source j) d.2.mask (B.paired j).value l x‖ₑ *
        ∏ i, (Item5ChildRequest.addressList (B.addressRemainder j) (fun _ => .single 0)
          (fun _ => .single 0) (if j ≠ 0 ∧ subword (e.1 :: e.2) a.1 i = [] then some j else none)
          (a.childRequests (D := D) H (B.source j) d.2.mask l x i)).cutoffMass F (fun _ _ _ => 1) := by
  intro H l x
  let w := Item5AddressFamily.allSegmentsWeight D 0 (fun _ => True)
  have hw : (fun _ _ _ => (1 : ENNReal)) = w := by
    funext ts links edges
    simp [w, Item5AddressFamily.allSegmentsWeight]
  rw [hw, vacuumLabelRows, Item5CenteredUnmarkedAddress.addressChildren,
    Item5AddressFamily.cutoffMass_withWickLinks_allSegments, Item5AddressFamily.cutoffMass_scale,
    Item5AddressFamily.cutoffMass_product_allSegments]
  simp [w, Item5AddressFamily.allSegmentsWeight, H, l, x]

/-- The absolute scalar mass on one original cutoff is bounded by the
rooted sum of its complete labels at the first source anchor. -/
theorem Item5PrimitivePrefix.addressVacuumRows_cutoffMass_le_rooted {D : KernelChart}
    (B : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff) (u : Pt)
    (p : Item5PinnedSources m u) :
    (B.addressVacuumRows j (item5VacuumPinnedWord p)).cutoffMass F (fun _ _ _ => 1) ≤
      ∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r + 1), ∑' v : Item5UnmarkedVacuumRootedLabel d m,
        let w := (item5UnmarkedVacuumRootedLabelEquiv d u).symm v
        if ∀ i, v.2.1.2 i ∈ Item5CenteredState.selection D j
            ((item5AllocationSlots v.1 i).map (v.2.2.1 i).2) then
          (B.vacuumLabelRows j (item5VacuumPinnedWord w.1) ⟨r, d⟩ w.2).cutoffMass F (fun _ _ _ => 1)
        else 0 := by
  classical
  let row (s : Item5PinnedSources m u) (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
      (a : Item5VacuumColor.Label ⟨r, d⟩ (item5VacuumPinnedWord s)) :=
    if Item5Observation.vacuumComponentsSelected D j (item5VacuumPinnedWord s)
        ⟨⟨r, d⟩, a.withChildLabel 0⟩ then
      (B.vacuumLabelRows j (item5VacuumPinnedWord s) ⟨r, d⟩ a).cutoffMass F (fun _ _ _ => 1)
    else 0
  rw [addressVacuumRows, Item5AddressFamily.cutoffMass_bind]
  simp only [Item5AddressFamily.cutoffMass_bind]
  calc
    _ = ∑ d ∈ (F.1.lattice j).vacuum,
        ∑ a ∈ Item5VacuumColor.labelWindow D j (item5VacuumPinnedWord p) d F, row p d.1 d.2 a := by
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun a ha => ?_
      have hsel : a.2.2.2 ∈ Finset.univ.pi (fun i =>
          Item5CenteredState.selection D j (subword
            ((item5VacuumPinnedWord p).1 :: (item5VacuumPinnedWord p).2) a.1 i)) := by
        simp only [Item5VacuumColor.labelWindow, hd, ite_true, Item5CenteredUnmarkedAddress.window,
          Finset.mem_sigma, Finset.mem_univ, true_and] at ha
        exact (Finset.mem_product.mp ha).2
      exact (ite_eq_left (fun i => Finset.mem_pi.mp hsel i (Finset.mem_univ i))).symm
    _ ≤ ∑' d : Item5VacuumColor, ∑' a : d.Label (item5VacuumPinnedWord p), row p d.1 d.2 a :=
      (Finset.sum_le_sum (fun d _ => ENNReal.sum_le_tsum (Item5VacuumColor.labelWindow D j _ d F))).trans
        (ENNReal.sum_le_tsum _)
    _ = ∑' r, ∑' d, ∑' a, row p r d a := ENNReal.tsum_sigma' _
    _ ≤ ∑' r, ∑' d, ∑' s, ∑' a, row s r d a := by
      exact ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun d =>
        ENNReal.le_tsum (f := fun s => ∑' a, row s r d a) p
    _ = _ := by
      refine tsum_congr fun r => tsum_congr fun d => ?_
      let f (w : Σ s : Item5PinnedSources m u,
          Item5VacuumColor.Label ⟨r, d⟩ (item5VacuumPinnedWord s)) := row w.1 r d w.2
      refine (ENNReal.tsum_sigma' f).symm.trans
        (((item5UnmarkedVacuumRootedLabelEquiv d u).symm.tsum_eq f).symm.trans ?_)
      refine tsum_congr fun v => ?_
      let a := (item5UnmarkedVacuumRootedLabelEquiv d u).symm v
      let marked : Item5VacuumRootedLabel d m := ⟨v.1, ⟨v.2.1.1, v.2.1.2, .inl 0⟩, v.2.2⟩
      let selected (w : Σ p : Item5PinnedSources m u, Item5CenteredAddress d.family
          ((item5VacuumPinnedWord p).1 :: (item5VacuumPinnedWord p).2)) :=
        Item5Observation.vacuumComponentsSelected D j (item5VacuumPinnedWord w.1) ⟨⟨r, d⟩, w.2⟩
      have h := (congrArg selected (item5UnmarkedVacuumRootedLabelEquiv_symm_withChildLabel d u v 0)).trans
        (propext (item5VacuumRootedLabelEquiv_symm_componentsSelected D j d u marked))
      change (if selected ⟨a.1, a.2.withChildLabel 0⟩ then _ else 0) = _
      rw [h]
      dsimp only [marked]
      split_ifs <;> rfl

end TiltedIsing.Impl.RG.Packet3
