-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPathMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope

/-! # One-step inequality on the actual inherited ordinary mark -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem ordinaryProbeMass_add (D : KernelChart) (F : Item5JointWindow) (j : ℕ)
    (A B : Item5OrdinaryRow → ENNReal) (r : Item5OrdinaryRow) :
    Item5OrdinaryTrimAddress.probeMass D F j (fun i => A i + B i) r =
      Item5OrdinaryTrimAddress.probeMass D F j A r +
        Item5OrdinaryTrimAddress.probeMass D F j B r := by
  simp only [Item5OrdinaryTrimAddress.probeMass_eq, mul_add, Finset.sum_add_distrib]
  split_ifs <;> ac_rfl

private theorem ordinaryFieldChange_inherited_cutoffMass {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (r : Item5OrdinaryRow) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (hh : X.history j = Y.history j) :
    let old := X.addressRemainder j
    let new := Y.addressRemainder j
    let marked := X.addressRemainderChange Y j
    (X.addressFieldChange Y j r.slot old new marked).cutoffMass F w =
      ((marked r.slot).scale ((1 + (Y.history j).2)⁻¹ ^ ((r.1 + 1) / 2))).cutoffMass F w +
        (X.addressFieldMarks Y j r.slot old new marked).cutoffMass F w := by
  intro old new marked
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  have hz : KernelChart.z H = KernelChart.z H' := congrArg Prod.snd hh
  have hL :
      (Item5CenteredState.localState D).prepared H (X.source j) [] (r.1 + 1) r.2.1 r.2.2.val =
      (Item5CenteredState.localState D).prepared H' (Y.source j) [] (r.1 + 1) r.2.1 r.2.2.val := by
    simp only [Item5CenteredState.prepared, Item5CenteredState.ordinaryInput, KernelChart.sourceInput,
      KernelChart.input, KernelChart.oldLocal, KernelChart.z, H, H', Fin.val_last, hh]
  have hzero : (Item5AddressFamily.single 0).cutoffMass F w = 0 := by
    simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single]
  rw [Item5PrimitivePrefix.addressFieldChange, Item5AddressFamily.cutoffMass_bind, Fintype.sum_bool, add_comm]
  change (Item5CarryMark.addressFamily H H' (X.source j) (Y.source j) r.slot old marked).cutoffMass F w +
    (X.addressFieldMarks Y j r.slot old new marked).cutoffMass F w = _
  rw [Item5CarryMark.addressFamily, Item5AddressFamily.cutoffMass_bind, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have hRatio (i : Fin ((r.1 + 1) / 2)) :
      item5ProductMark (fun _ => (1 + KernelChart.z H)⁻¹)
        (fun _ => (1 + KernelChart.z H')⁻¹) i = 0 := by
    rw [hz]
    simp [item5ProductMark]
  simp only [Fintype.sum_unique, Item5AddressFamily.cutoffMass_scale, Item5OrdinaryRow.slot,
    hL, sub_self, hzero, add_zero]
  simp only [hRatio, enorm_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

/-- A later ordinary chronological mark has exactly the direct carry
and its absolute Wick-address mass. Only the Wick part uses the
general sampler column constant. -/
theorem Item5PrimitivePrefix.addressRemainderChange_ordinary_inherited_step
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (hv : D.sampler.Valid D.shell (j + 2)) (κ b Ctrim : ℝ)
    (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hz : ‖(Y.history (j + 1)).2‖ ≤ 1 / 96)
    (hh : X.history (j + 1) = Y.history (j + 1)) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A (r : Item5OrdinaryRow) := (X.addressRemainderChange Y (j + 1) r.slot).cutoffMass F w
    let W (r : Item5OrdinaryRow) :=
      (X.addressFieldMarks Y (j + 1) r.slot (X.addressRemainder (j + 1))
        (Y.addressRemainder (j + 1)) (X.addressRemainderChange Y (j + 1))).cutoffMass F w
    (∀ f : Item5OrdinaryRow → ENNReal,
      Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 (j + 1) f) κ b t t ≤
        ENNReal.ofReal Ctrim * Item5OrdinaryRow.mass f κ b s t) →
    Item5OrdinaryRow.mass
        (fun r => (X.addressRemainderChange Y (j + 2) r.slot).cutoffMass F w) κ b t t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * Item5OrdinaryRow.mass A κ b s s +
        ENNReal.ofReal Ctrim * Item5OrdinaryRow.mass W κ b s t := by
  intro s t w A W htrim
  let B (r : Item5OrdinaryRow) :=
    ((X.addressRemainderChange Y (j + 1) r.slot).scale
      ((1 + (Y.history (j + 1)).2)⁻¹ ^ ((r.1 + 1) / 2))).cutoffMass F w
  have hfield (r : Item5OrdinaryRow) :
    (X.addressFieldChange Y (j + 1) r.slot (X.addressRemainder (j + 1))
      (Y.addressRemainder (j + 1)) (X.addressRemainderChange Y (j + 1))).cutoffMass F w =
      B r + W r := ordinaryFieldChange_inherited_cutoffMass X Y (j + 1) r F w hh
  simp_rw [X.addressRemainderChange_succ_ordinary_cutoffMass Y, hfield,
    ordinaryProbeMass_add, Item5OrdinaryRow.mass_add]
  exact add_le_add (X.addressRemainderChange_ordinary_inheritedCarry_mass Y j F w hv κ b hκ hb hz)
    (htrim W)

end TiltedIsing.Impl.RG.Packet3
