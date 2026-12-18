-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedAddressMass

import TiltedIsing.Impl.RG.RenormalizedTreeCovariantKernels

/-! # Re-anchoring the ordinary inputs of a mixed finite prefix

The ordinary sector is reconstructed at relative positions inside each
exterior probe. The trim columns remain at their fixed anchored inputs.
-/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The absolute coefficient of a covariant ordinary kernel is unchanged
when all legs are shifted to a common new origin. -/
theorem item5_ordinaryEnorm_translate {p} (K : JetKernel p) (n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    ‖K.value n a (fun i => x i + t)‖ₑ = ‖K.value n a x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, K.norm_translate]

private theorem item5_ordinaryTreeLength_translate (s : ℝ) {n : ℕ}
    (x : Fin n → Pt) (t : Pt) :
    conditionalRGPositionTreeLength s (fun i => x i + t) =
      conditionalRGPositionTreeLength s x := by
  simp only [conditionalRGPositionTreeLength, conditionalRGPositionTreeCost,
    conditionalRGScaledEdgeLength, Prod.fst_add, Prod.snd_add, Int.cast_add,
    add_sub_add_right_eq_sub]

private theorem item5_ordinaryEndpointPositions_translate {n : ℕ} (a : Fin n → JetLeg)
    (x : Fin n → Pt) (t : Pt) :
    (Item5RemainderSlot.mk [] n a (fun i => x i + t)).endpointPositions =
      fun i => (Item5RemainderSlot.mk [] n a x).endpointPositions i + t := by
  funext i
  refine Fin.addCases (fun v => ?_) (fun v => v.elim0) i
  simp only [Item5RemainderSlot.endpointPositions, Fin.append_left]

private theorem item5_ordinaryEndpointWeight_translate (D : KernelChart) (τ : ℝ)
    (keep : List (Option ℕ) → Prop) (tags : List (Option ℕ)) {n : ℕ}
    (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    Item5AddressFamily.allSegmentsWeight D τ keep tags []
        ((Item5RemainderSlot.mk [] n a (fun i => x i + t)).endpointLinks
          (infraredScale D.shell 0)) =
      Item5AddressFamily.allSegmentsWeight D τ keep tags []
        ((Item5RemainderSlot.mk [] n a x).endpointLinks (infraredScale D.shell 0)) := by
  unfold Item5AddressFamily.allSegmentsWeight
  simp only [Item5RemainderSlot.endpointLinks_sum, item5_ordinaryEndpointPositions_translate,
    item5_ordinaryTreeLength_translate]

namespace Item5PrimitivePrefix

variable {D : KernelChart}

private theorem addressRemainder_zero_nil_eq (X : Item5PrimitivePrefix D)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → Pt) :
    X.addressRemainder 0 ⟨[], n, a, x⟩ =
      ((Item5AddressFamily.single (X.ordinary.value n a x)).withEndpointLinks
        ((Item5RemainderSlot.mk [] n a x).endpointLinks (infraredScale D.shell 0))).atOrdinaryEndpoint
          none := by
  rw [addressRemainder]
  exact ite_eq_left rfl

/-- The unchanged shell-zero address is one ordinary endpoint, with
its complete internal tree and its original tag. -/
theorem addressRemainder_zero_ordinary_cutoffMass (X : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) {n : ℕ}
    (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (X.addressRemainder 0 ⟨[], n, a, x⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) =
      ‖X.ordinary.value n a x‖ₑ * Item5AddressFamily.allSegmentsWeight D τ keep [none] []
        ((Item5RemainderSlot.mk [] n a x).endpointLinks (infraredScale D.shell 0)) := by
  rw [X.addressRemainder_zero_nil_eq a x]
  simp only [Item5AddressFamily.cutoffMass, Item5AddressFamily.atOrdinaryEndpoint,
    Item5AddressFamily.withEndpointLinks, Item5AddressFamily.single, List.append_nil, Fintype.sum_unique]

/-- The distinguished shell-zero address has no untouched endpoint
tag. The difference is taken at the original ordered field slot. -/
theorem addressRemainderChange_zero_ordinary_cutoffMass (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) {n : ℕ}
    (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (X.addressRemainderChange Y 0 ⟨[], n, a, x⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) =
      ‖(Y.ordinary.add (X.ordinary.smul (-1))).value n a x‖ₑ *
        Item5AddressFamily.allSegmentsWeight D τ keep [] []
          ((Item5RemainderSlot.mk [] n a x).endpointLinks (infraredScale D.shell 0)) := by
  simp only [addressRemainderChange, Item5RemainderSlot.read, Item5CenteredState.remainder,
    Item5AddressFamily.cutoffMass, Item5AddressFamily.withEndpointLinks, Item5AddressFamily.single,
    Fintype.sum_unique, List.append_nil, JetKernel.add, JetKernel.smul, neg_one_mul, sub_eq_add_neg]

/-- The unchanged initial ordinary address is pinned after retaining
the path cost. Ties between minimizing trees preserve the total length. -/
theorem addressRemainder_zero_ordinary_recenter (X : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) {n : ℕ}
    (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    (X.addressRemainder 0 ⟨[], n, a, fun i => x i + t⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) =
      (X.addressRemainder 0 ⟨[], n, a, x⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) := by
  rw [X.addressRemainder_zero_ordinary_cutoffMass F τ keep a (fun i => x i + t),
    X.addressRemainder_zero_ordinary_cutoffMass F τ keep a x,
    item5_ordinaryEnorm_translate, item5_ordinaryEndpointWeight_translate]

/-- The literal signed initial switch re-anchors with the same total
internal path cost. The signed difference is formed before its norm. -/
theorem addressRemainderChange_zero_ordinary_recenter (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) {n : ℕ}
    (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    (X.addressRemainderChange Y 0 ⟨[], n, a, fun i => x i + t⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) =
      (X.addressRemainderChange Y 0 ⟨[], n, a, x⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) := by
  rw [X.addressRemainderChange_zero_ordinary_cutoffMass Y F τ keep a (fun i => x i + t),
    X.addressRemainderChange_zero_ordinary_cutoffMass Y F τ keep a x,
    item5_ordinaryEnorm_translate, item5_ordinaryEndpointWeight_translate]

end Item5PrimitivePrefix

namespace Item5RemainderSlot

/-- The relative ordinary field probe is independent of the global
origin. Its exterior sign and unit character have the same magnitude. -/
theorem exteriorProbe_ordinary_recenter (D : KernelChart) {n : ℕ}
    (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) (π : Equiv.Perm (Fin n)) :
    let P := (Item5RemainderSlot.mk [] n a (fun i => x i + t)).exteriorProbe D π
    let Q := (Item5RemainderSlot.mk [] n a x).exteriorProbe D π
    P.slot = Q.slot ∧ ‖P.weight‖ₑ = ‖Q.weight‖ₑ := by
  cases n with
  | zero =>
    refine ⟨?_, rfl⟩
    exact congrArg (fun y => Item5RemainderSlot.mk [] 0 a y) (Subsingleton.elim _ _)
  | succ n =>
    simp only [exteriorProbe, Function.comp_apply, add_sub_add_right_eq_sub, true_and]
    split_ifs
    · simp only [← ofReal_norm, norm_mul, renormalizedLatticeCharacter_norm]
    · rfl

end Item5RemainderSlot

end TiltedIsing.Impl.RG.Packet3
