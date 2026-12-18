-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPrefixRecenter

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickChildSlices
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry

/-! # Complete-label slices for actually allocated ordinary children -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryRow

/-- The ordinary child contribution at fixed ordered jet labels, before
the degree factorial and the engineering weight are applied. -/
@[expose] noncomputable def slice (A : Item5OrdinaryRow → ENNReal) (κ s : ℝ) {n : ℕ}
    (a : Fin (n + 1) → JetLeg) : ENNReal :=
  ∑' z : RGAnchoredPositionTuple n, ENNReal.ofReal
      (s ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) *
    A ⟨n, a, z⟩

/-- The original ordinary occurrence mass partitions into complete
child label slices. There is no multiplicity for a choice of pivot. -/
theorem mass_eq_tsum_slices (A : Item5OrdinaryRow → ENNReal) (κ b s : ℝ) :
    mass A κ b s s = ∑' n : ℕ, if n = 0 then 0 else
      (ENNReal.ofReal (b ^ (n + 1) * s ^ (((n + 1 : ℕ) : ℝ) / 2 - 2)) *
        ((n + 1).factorial : ENNReal)⁻¹) * ∑' a : Fin (n + 1) → JetLeg, slice A κ s a := by
  rw [mass, ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp only [hn, ite_true, tsum_zero]
  · simp only [hn, ite_false]
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro a
    rw [slice, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro z
    simp only [weight, ← mul_assoc]

/-- A weighted sum on the original Wick pivot is the complete label
slice at the first field anchor, for a translation-invariant mass. -/
theorem pinned_slice_eq_of_recenter {n : ℕ} (A : (Fin (n + 1) → JetLeg) →
    (Fin (n + 1) → Pt) → ENNReal)
    (hA : ∀ a x (t : Pt), A a (fun i => x i + t) = A a x)
    (κ s : ℝ) (pivot : Fin (n + 1)) (a : Fin (n + 1) → JetLeg)
    (mask : (Fin (n + 1) → JetLeg) → Prop) :
    (∑' y : {y : Fin (n + 1) → JetLeg × Pt // (y pivot).2 = 0},
      if (fun k => (y.val k).1) = a ∧ mask a then
        ENNReal.ofReal (s ^ jetWordOrder a *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2)))) *
          A a (fun k => (y.val k).2)
      else 0) =
      if mask a then ∑' z : RGAnchoredPositionTuple n, ENNReal.ofReal
        (s ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) * A a z.val
      else 0 := by
  let e := wickChildPinnedLabelsEquiv pivot
  let f (y : {y : Fin (n + 1) → JetLeg × Pt // (y pivot).2 = 0}) :=
    if (fun k => (y.val k).1) = a ∧ mask a then
      ENNReal.ofReal (s ^ jetWordOrder a *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2)))) *
        A a (fun k => (y.val k).2)
    else 0
  change (∑' y, f y) = _
  rw [← e.tsum_eq f, ENNReal.tsum_prod']
  have hpoint (l : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n) :
      f (e (l, z)) = if l = a ∧ mask a then
        ENNReal.ofReal (s ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) *
          A a z.val else 0 := by
    dsimp only [e, f, wickChildPinnedLabelsEquiv, Equiv.coe_fn_mk]
    simp only [sub_eq_add_neg, wickSpatialLength_sites_translate, hA]
  simp_rw [hpoint]
  by_cases ha : mask a
  · let W (z : RGAnchoredPositionTuple n) := ENNReal.ofReal
        (s ^ jetWordOrder a * Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val))) * A a z.val
    have hsum (l : Fin (n + 1) → JetLeg) :
        (∑' z, if l = a ∧ mask a then W z else 0) = if l = a then ∑' z, W z else 0 := by
      by_cases hl : l = a <;> simp only [hl, ha, true_and, false_and,
        ite_true, ite_false, tsum_zero]
    change (∑' l, ∑' z, if l = a ∧ mask a then W z else 0) = _
    simp_rw [hsum]
    rw [tsum_fintype]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ha, W]
  · simp only [ha, and_false, ite_false, tsum_zero]

end Item5OrdinaryRow

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The ordinary regular input of an actual allocated child can be
summed at its Wick pivot on the common finite cutoff. The distinguished
endpoint tags and all scale-indexed spatial charges remain in the slice. -/
theorem addressRemainder_ordinary_pinned_slice (X : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {n : ℕ} (κ s : ℝ) (pivot : Fin (n + 1)) (a : Fin (n + 1) → JetLeg)
    (mask : (Fin (n + 1) → JetLeg) → Prop) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    (∑' y : {y : Fin (n + 1) → JetLeg × Pt // (y pivot).2 = 0},
      if (fun k => (y.val k).1) = a ∧ mask a then
        ENNReal.ofReal (s ^ jetWordOrder a *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2)))) *
          (X.addressRemainder j ⟨[], n + 1, a, fun k => (y.val k).2⟩).cutoffMass F w
      else 0) =
      if mask a then Item5OrdinaryRow.slice
        (fun r => (X.addressRemainder j r.slot).cutoffMass F w) κ s a else 0 := by
  intro w
  exact Item5OrdinaryRow.pinned_slice_eq_of_recenter
    (fun l x => (X.addressRemainder j ⟨[], n + 1, l, x⟩).cutoffMass F w)
    (fun l x t => X.addressRemainder_ordinary_recenter j F τ keep l x t) κ s pivot a mask

/-- The same complete-label slice is valid for an inherited ordinary
mark, after forming its signed initial switch and complete Wick fibres. -/
theorem addressRemainderChange_ordinary_pinned_slice (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {n : ℕ} (κ s : ℝ) (pivot : Fin (n + 1)) (a : Fin (n + 1) → JetLeg)
    (mask : (Fin (n + 1) → JetLeg) → Prop) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    (∑' y : {y : Fin (n + 1) → JetLeg × Pt // (y pivot).2 = 0},
      if (fun k => (y.val k).1) = a ∧ mask a then
        ENNReal.ofReal (s ^ jetWordOrder a *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2)))) *
          (X.addressRemainderChange Y j ⟨[], n + 1, a, fun k => (y.val k).2⟩).cutoffMass F w
      else 0) =
      if mask a then Item5OrdinaryRow.slice
        (fun r => (X.addressRemainderChange Y j r.slot).cutoffMass F w) κ s a else 0 := by
  intro w
  exact Item5OrdinaryRow.pinned_slice_eq_of_recenter
    (fun l x => (X.addressRemainderChange Y j ⟨[], n + 1, l, x⟩).cutoffMass F w)
    (fun l x t => X.addressRemainderChange_ordinary_recenter Y j F τ keep l x t) κ s pivot a mask

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
