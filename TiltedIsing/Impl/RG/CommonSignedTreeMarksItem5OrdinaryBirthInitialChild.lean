-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthSelectedChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPathMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchCutoff
import Mathlib.Tactic

/-! # Vanishing of shell-zero selected ordinary Wick children -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

/-- On the actual shell-zero cutoff a distinguished ordinary child of
a primitive birth has zero mass. Both cursors use the switched initial
endpoint and the incoming ratio is one. Thus this statement also
covers the one-child contraction and every required tag. -/
theorem cutoffMass_ordinaryBirthInitialChild_eq_zero
    {D : KernelChart} {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (addr : Item5CenteredAddress a []) (P Q : Item5PrimitivePrefix D)
    (hP : (P.history 0).2 = 0) (hQ : (Q.history 0).2 = 0)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (k : Fin (r + 1))
    (hk : addr.2.2.2.2 = .inl k) (hc : addr.2.2.2.1 k (Finset.mem_univ k) = .regular)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let X := P.replaceBefore Q 0
    let Y := P.replaceBefore Q 1
    let H : Hist 0 := fun i => X.history i.val
    let K : Hist 0 := fun i => Y.history i.val
    (addr.addressChildren (D := D) H K (X.source 0) (Y.source 0) mask (X.paired 0).value
      (Y.paired 0).value l x (X.addressRemainder 0) (Y.addressRemainder 0)
      (X.addressRemainderChange Y 0)).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep) = 0 := by
  intro X Y H K
  let W := Item5AddressFamily.allSegmentsWeight D τ
  let a₀ := addr.addressChildren (D := D) H K (X.source 0) (Y.source 0) mask
    (X.paired 0).value (Y.paired 0).value l x (X.addressRemainder 0)
    (Y.addressRemainder 0) (X.addressRemainderChange Y 0)
  have hz : KernelChart.z H = 0 := hP
  have hz' : KernelChart.z K = 0 := hQ
  have herr := addr.cutoffMass_birthChild_eq (D := D) (j := 0) P Q mask l x k hk F
    (W (fun _ => True))
  dsimp only at herr
  let slot := addr.childSlot l x k
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  have hw : slot.word = [] := by simp [slot, childSlot, subword]
  rw [show (addr.childSlot l x k).word = [] from hw, hc] at herr
  rw [item5_localChild_ordinary_zero D K hz' (Y.source 0) a mask k z,
    item5_localChild_ordinary_zero D H hz (X.source 0) a mask k z, hz, hz'] at herr
  have hsingle : (Item5AddressFamily.single 0).cutoffMass F (W (fun _ => True)) = 0 := by
    simp only [Item5AddressFamily.cutoffMass, Item5AddressFamily.single,
      enorm_zero, zero_mul, Finset.sum_const_zero]
  have hchild : (Item5ChildRequest.addressList (X.addressRemainder 0) (Y.addressRemainder 0)
    (X.addressRemainderChange Y 0) none (addr.childRequests (D := D) H K (X.source 0) (Y.source 0)
      mask l x k)).cutoffMass F (W (fun _ => True)) = 0 := by
    simpa only [sub_self, hsingle, enorm_zero, zero_mul, add_zero] using herr
  have hunrestricted : a₀.cutoffMass F (W (fun _ => True)) = 0 := by
    have hprod := addr.cutoffMass_marked_allSegments (D := D) H K (X.source 0) (Y.source 0)
      mask (X.paired 0).value (Y.paired 0).value l x (X.addressRemainder 0)
      (Y.addressRemainder 0) (X.addressRemainderChange Y 0) F τ
    dsimp only at hprod
    simp only [ne_eq, not_true_eq_false, false_and, ite_false] at hprod
    rw [show a₀.cutoffMass F (W (fun _ => True)) = _ from hprod,
      Finset.prod_eq_zero (Finset.mem_univ k) hchild, mul_zero]
  change a₀.cutoffMass F (W keep) = 0
  refine le_antisymm (?_ : a₀.cutoffMass F (W keep) ≤ 0) bot_le
  rw [← hunrestricted]
  unfold Item5AddressFamily.cutoffMass
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_right
  by_cases hkeep : keep (a₀.ordinaryEndpoints i) <;>
    simp [W, Item5AddressFamily.allSegmentsWeight, hkeep]

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
