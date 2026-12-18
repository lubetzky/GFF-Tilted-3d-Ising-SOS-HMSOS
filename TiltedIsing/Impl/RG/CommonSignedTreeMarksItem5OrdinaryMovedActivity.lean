-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryLocalActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryMovedSlice

import Mathlib.Tactic

/-! # The old-unit activity of a moved sibling in the actual cutoff -/

public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- At its fixed field the actual oriented slope sibling supplies its
old-unit complete-label activity after charging one displacement
radius. The incoming degree-two normalizer remains explicit for the
pairing-unit cancellation. -/
theorem ordinaryPinnedBranchInput_slope_activity_le_of_oriented
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ τ R : ℝ) (hR : 0 ≤ R) (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (hi : i ≠ k) (α : Fin (q + q + n) → JetLeg) (w axis : Fin 2)
    (hkind : c i = .oldSlope w axis ∨ c i = .kinetic w axis)
    (L : WickSineLeaf a i) (hL : item5OrientedSlope a i α w axis = some L) :
    let P := if i < k then Y else X
    let H : Hist (j + 1) := fun u => P.history u.val
    let l := α ∘ (a.words i).get
    let A (y : {y : Fin (a.words i).length → JetLeg × Pt // (y L.fixed).2 = 0}) :=
      (if (Prod.fst ∘ y.val) = l then
        X.ordinaryPinnedBranchInput Y (j + 1) F κ τ keep a mask c k i α y.val else 0).toReal
    Summable A ∧ R * (∑' y, A y) ≤ ‖(1 + KernelChart.z H)⁻¹‖ *
      (if keep [some (j + 1)] then Item5InputComponent.oldUnitLabelSlice D H κ R (c i) l else 0) := by
  intro P H l A
  let z := KernelChart.z H
  let ζ := 1 + z
  let d := (H (Fin.last (j + 1))).1
  let v := if c i = .oldSlope w axis then d.2.1 w axis + z * D.unitJet w axis
    else -(z * D.unitJet w axis)
  have hn : c i ≠ .regular := by rcases hkind with hc | hc <;> simp [hc]
  have hv :
      ((Item5CenteredState.localState D).component H (P.source (j + 1)) [] (c i)).slope =
        some ((w, axis), ζ⁻¹ * v) := by
    rcases hkind with hc | hc <;>
      simp [hc, Item5CenteredState.component, v, ζ, d, z]
  obtain ⟨hs, hmass⟩ := X.ordinaryPinnedBranchInput_slope_summable_of_oriented Y (j + 1)
    F κ τ keep a mask c k i hi hn α w axis (ζ⁻¹ * v) L hL hv
  refine ⟨hs, (mul_le_mul_of_nonneg_left hmass hR).trans_eq ?_⟩
  have hslice : Item5InputComponent.oldUnitLabelSlice D H κ R (c i) l =
      R * wickSineSlopeLabelSlice w v l := by
    rcases hkind with hc | hc <;> simp [hc, Item5InputComponent.oldUnitLabelSlice, v, d, z]
  rw [hslice]
  by_cases ht : keep [some (j + 1)]
  · simp only [ht, ite_true, wickSineSlopeLabelSlice, norm_mul]
    split_ifs <;> simp [ζ, z, mul_left_comm]
  · simp [ht]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
