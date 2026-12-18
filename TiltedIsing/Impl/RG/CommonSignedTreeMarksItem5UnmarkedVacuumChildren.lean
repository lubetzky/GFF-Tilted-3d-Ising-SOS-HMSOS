-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnmarkedVacuumPlacement

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveSibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressChildren

/-! # Original child masses of the one-sided scalar row -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The original unmarked child is the sum of its prescribed local
mass and its normalized recursive mass on the common cutoff. This
applies at every source allocation, also for a unary vacuum label. -/
theorem Item5CenteredUnmarkedAddress.cutoffMass_child_eq_local_add_recursive
    {D : KernelChart} {r q n j : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    {e : SourceWord} (addr : Item5CenteredUnmarkedAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1))
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) (site : Option ℕ) :
    let S := addr.childSlot l x i
    let c := addr.2.2.2 i (Finset.mem_univ i)
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let L := (Item5CenteredState.localState D).childPart H Γ S.word c a mask i z (.inr ())
    (Item5ChildRequest.addressList earlier (fun _ => .single 0) (fun _ => .single 0) site
        (addr.childRequests (D := D) H Γ mask l x i)).cutoffMass F (fun _ _ _ => 1) =
      ‖L‖ₑ + if c = .regular ∧ mask i S.legs then
        ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
          (earlier S).cutoffMass F (fun _ _ _ => 1) else 0 := by
  intro S c z L
  let weight : ℂ := if c = .regular ∧ mask i S.legs then
    (1 + KernelChart.z H)⁻¹ ^ (S.degree / 2) else 0
  let Q := [Item5ChildRequest.localTerm L, .oldRemainder S weight]
  have hQ : addr.childRequests (D := D) H Γ mask l x i = Q := rfl
  rw [hQ, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
  change (∑ t : Fin 2, (Item5ChildRequest.addressFamily earlier (fun _ => .single 0)
    (fun _ => .single 0) site (Q.get t)).cutoffMass F (fun _ _ _ => 1)) = _
  rw [Fin.sum_univ_two, show Q.get 0 = .localTerm L from rfl, show Q.get 1 = .oldRemainder S weight from rfl]
  have hL : (Item5ChildRequest.addressFamily earlier (fun _ => .single 0)
      (fun _ => .single 0) site (.localTerm L)).cutoffMass F (fun _ _ _ => 1) = ‖L‖ₑ := by
    cases site <;> simp only [Item5ChildRequest.addressFamily,
      Item5AddressFamily.cutoffMass, Item5AddressFamily.single, Item5AddressFamily.atOrdinaryEndpoint,
      Fintype.sum_unique, mul_one]
  rw [hL, Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale]
  unfold weight
  split_ifs <;> simp only [enorm_zero, zero_mul]

/-- The full original one-sided vacuum row in source-pinned coordinates.
The parent uses the same complete signed Wick history as the inherited
estimate and every child is read at its actual moving request. -/
theorem Item5PrimitivePrefix.vacuumLabelRows_cutoffMass_rooted_eq {D : KernelChart}
    (B : Item5PrimitivePrefix D) (j : ℕ) {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt)
    (v : Item5UnmarkedVacuumRootedLabel d m) (F : Item5Cutoff) :
    let a := (item5UnmarkedVacuumRootedLabelEquiv d u).symm v
    let mark : Item5VacuumRootedLabel d m := ⟨v.1, ⟨v.2.1.1, v.2.1.2, .inl 0⟩, v.2.2⟩
    let p := (item5PinnedBranchEquiv d.family d.vacuumPivot v.1 u).symm v.2.2
    let H : Hist j := fun t => B.history t.val
    let S i := item5RootedBranchChildRequest d.family d.vacuumPivot v.1 u v.2.2.1 v.2.2.2 i
    (B.vacuumLabelRows j (item5VacuumPinnedWord a.1) ⟨r, d⟩ a.2).cutoffMass F (fun _ _ _ => 1) =
      Item5VacuumRootedLabel.parentMass B B j d u mark 0 *
        ∏ i, (‖(Item5CenteredState.localState D).childPart H (B.source j)
          (S i).word (v.2.1.2 i) d.family d.mask i p.1 (.inr ())‖ₑ +
          if v.2.1.2 i = .regular ∧ d.mask i (S i).legs then
            ‖(1 + KernelChart.z H)⁻¹ ^ ((S i).degree / 2)‖ₑ *
              (B.addressRemainder j (S i)).cutoffMass F (fun _ _ _ => 1) else 0) := by
  intro a mark p H S
  let l (i : _) : JetLeg := (Fin.cast d.vacuum i).elim0
  let x (i : _) : Pt := (Fin.cast d.vacuum i).elim0
  have hpos : jetKernelOneStepOccurrences a.2.2.2.1 l x = p.1 :=
    congrArg Prod.fst (item5UnmarkedVacuumRootedLabelEquiv_symm_complete d u v)
  have hc (i : Fin (r + 1)) : a.2.2.2.2 i (Finset.mem_univ i) = v.2.1.2 i := by
    rcases v with ⟨owner, ⟨h, c⟩, z, y⟩
    rfl
  rw [B.vacuumLabelRows_cutoffMass_eq_product,
    B.vacuumLabelRows_rooted_wickFactor_enorm_eq j d u v 0]
  apply congrArg (Item5VacuumRootedLabel.parentMass B B j d u mark 0 * ·)
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := a.2.cutoffMass_child_eq_local_add_recursive (D := D) H (B.source j) d.mask l x i
    (B.addressRemainder j) F
    (if j ≠ 0 ∧ subword ((item5VacuumPinnedWord a.1).1 :: (item5VacuumPinnedWord a.1).2) a.2.1 i = []
      then some j else none)
  have hslot : a.2.childSlot l x i = S i :=
    item5UnmarkedVacuumRootedLabelEquiv_symm_childSlot d u v i
  rw [h]
  let legsEq {A B : Item5RemainderSlot} (h : A = B) : HEq A.legs B.legs := h ▸ HEq.rfl
  have hlegs : (a.2.childSlot l x i).legs = (S i).legs := eq_of_heq (legsEq hslot)
  have hd : (a.2.childSlot l x i).degree = (S i).degree := congrArg Item5RemainderSlot.degree hslot
  have hw : (a.2.childSlot l x i).word = (S i).word := congrArg Item5RemainderSlot.word hslot
  have hR : (B.addressRemainder j (a.2.childSlot l x i)).cutoffMass F (fun _ _ _ => 1) =
      (B.addressRemainder j (S i)).cutoffMass F (fun _ _ _ => 1) :=
    congrArg (fun T => (B.addressRemainder j T).cutoffMass F (fun _ _ _ => 1)) hslot
  rw [hc i, hpos, hlegs, hd, hw, hR]

end TiltedIsing.Impl.RG.Packet3
