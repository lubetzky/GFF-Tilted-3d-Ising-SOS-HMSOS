-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryAddress

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry

/-! # Summation at the retained pin of the actual unary child -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The single child's local slots are the original complete Wick slots
in their original occurrence order. -/
@[expose] noncomputable def item5UnarySlots {N : ℕ} (a : GaussianOccurrenceFamily (Fin 1) N) :
    Fin (a.words 0).length ≃ Fin N :=
  Equiv.ofBijective (a.words 0).get ⟨(firstTreeOccurrenceWord_nodup a 0).injective_get, by
    intro i
    obtain ⟨⟨k, j⟩, hj⟩ := (firstTreeOccurrenceSlot_bijective a).2 i
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact ⟨j, hj⟩⟩

/-- Summing the actual child at the retained Wick pin transports its
ordinary joined mass to the original complete label slices. This is
an equality on the absolute address masses of a prefix. The mask
continues to see the original ordered child labels. -/
theorem Item5PrimitivePrefix.addressRemainderChange_unary_positions
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (κ s τ : ℝ) (keep : List (Option ℕ) → Prop)
    {q n d : ℕ} (a : GaussianOccurrenceFamily (Fin 1) (q + q + n))
    (hd : (a.words 0).length = d + 1) (pin : Fin n)
    (mask : (Fin (d + 1) → JetLeg) → Prop) :
    let e := (Fin.castOrderIso hd.symm).toEquiv.trans (item5UnarySlots a)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A (r : Item5OrdinaryRow) := (X.addressRemainderChange Y j r.slot).cutoffMass F w
    (∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
      let l := fun i => (z.val (e i)).1
      let x := fun i => (z.val (e i)).2
      if mask l then
        ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
          (X.addressRemainderChange Y j ⟨[], d + 1, l, x⟩).cutoffMass F w
      else 0) =
      ∑' l : Fin (d + 1) → JetLeg, if mask l then Item5OrdinaryRow.slice A κ s l else 0 := by
  intro e w A
  let v := Fin.natAdd (q + q) pin
  let pivot := e.symm v
  let T := Equiv.arrowCongr e.symm (Equiv.refl (JetLeg × Pt))
  let E := T.subtypeEquiv (p := fun z => (z v).2 = 0) (q := fun y => (y pivot).2 = 0)
    (fun z => by change (z v).2 = 0 ↔ (z (e pivot)).2 = 0; rw [e.apply_symm_apply v])
  let B (l : Fin (d + 1) → JetLeg) (x : Fin (d + 1) → Pt) :=
    (X.addressRemainderChange Y j ⟨[], d + 1, l, x⟩).cutoffMass F w
  let f (y : {y : Fin (d + 1) → JetLeg × Pt // (y pivot).2 = 0}) :=
    let l := Prod.fst ∘ y.val
    let x := Prod.snd ∘ y.val
    if mask l then
      ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
        B l x
    else 0
  change (∑' z, f (E z)) = _
  rw [E.tsum_eq, ← (wickChildPinnedLabelsEquiv pivot).tsum_eq f, ENNReal.tsum_prod']
  apply tsum_congr
  intro l
  by_cases h : mask l
  · rw [ite_eq_left h, Item5OrdinaryRow.slice]
    apply tsum_congr
    intro z
    change (if mask l then
      ENNReal.ofReal (s ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun i => z.val i - z.val pivot)))) *
          B l (fun i => z.val i - z.val pivot) else 0) = _
    simp only [h, ite_true, sub_eq_add_neg, wickSpatialLength_sites_translate]
    exact congrArg (_ * ·) (X.addressRemainderChange_ordinary_recenter Y j F τ keep l z.val
      (-z.val pivot))
  · rw [ite_eq_right h]
    have hz (z : RGAnchoredPositionTuple d) : f (wickChildPinnedLabelsEquiv pivot (l, z)) = 0 := by
      change (if mask l then _ else 0) = 0
      rw [ite_eq_right h]
    simp only [hz, tsum_zero]

end TiltedIsing.Impl.RG.Packet3
