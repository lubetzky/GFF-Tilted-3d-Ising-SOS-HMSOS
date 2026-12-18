-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceColumns
public import TiltedIsing.Impl.RG.RouteBFieldPins

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceGroupedEquiv
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentGate
import TiltedIsing.Impl.RG.RouteBFieldGroupedCount
import Mathlib.Tactic

/-! # Restored child products for the original fresh covariance columns -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

private theorem covarianceColumn_atPlacement
    {D : KernelChart} {m r : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (pivot : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external))
    (owner : Fin (m + 1) → Fin (r + 2)) (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
    (mark : Fin h.1.val.toList.length ⊕
      (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length)))
    (u : Pt) (F : Item5Cutoff) {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (ht : 0 < t) (τ : ℝ) :
    let W := X.sourceWickAddresses Y j false
    let keep := fun _ : List (Option ℕ) => True
    let R := item5RelativeOccurrenceRow W (D.item5PositiveAddressTransport.wick X Y j false m)
      F (Item5AddressFamily.allSegmentsWeight D τ keep) κ b (infraredScale D.shell j) t
    let v : Item5BranchRootedLabel d.family m (pivot r d) := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
    let a := (rootedEquiv (u := 0) (pivot r d)).symm v
    let p := (item5PinnedBranchEquiv d.family (pivot r d) owner u).symm (z, x)
    let E := covarianceGroupedEquiv X Y j m pivot
    let L := Item5RootedCutoffColumn.placedEquiv X Y j m pivot
    (∑' w : (childFamily X Y j d a).Ix,
      let read := (L (E ⟨r, d, π, owner, h, c, z, x, mark, w⟩).val).original
      R u read * packet9RelativeSourceTest A u read.1) ≤
    rootedBranchFactor X Y j d (pivot r d) v κ b t τ 0 *
      (∏ i, (∑' a, rootedRequestMass X Y j d (pivot r d) v F κ τ i keep u a)) *
      ∏ i, ‖A i (p.2.val i)‖ₑ := by
  intro W keep R v a p E L
  have hp (w : (childFamily X Y j d a).Ix) :
      (L (E ⟨r, d, π, owner, h, c, z, x, mark, w⟩).val).original =
        originalColumn X Y j d a w := by
    have he : (E ⟨r, d, π, owner, h, c, z, x, mark, w⟩).val = ⟨r, d, v, w⟩ := rfl
    exact (congrArg (fun q => (L q).original) he).trans
      (packet9_original_placedEquiv X Y pivot ⟨r, d, v, w⟩)
  refine (ENNReal.tsum_le_tsum fun w => ?_).trans
    (packet9_testedOriginalFieldColumns_le_rootedRequestSums X Y j d (pivot r d) v u F A hκ hb ht τ)
  rw [hp]
  change R u (originalColumn X Y j d a w) *
      packet9RelativeSourceTest A u (originalColumn X Y j d a w).1 ≤
    R u (originalColumn X Y j d a w) * ∏ i, ‖A i (p.2.val i)‖ₑ
  have he : packet9RelativeSourceTest A u (originalColumn X Y j d a w).1 =
      ∏ i, ‖A i (p.2.val i)‖ₑ :=
    packet9_relativeSourceTest_originalColumn X Y j A d (pivot r d) v u w
  rw [he]

private theorem covariancePlacement_tsum_le {Z X K U : Type} {W : Z → X → K → Type}
    (f : (Σ z : Z, Σ x : X, Σ k : K, W z x k) → U → ENNReal)
    (g : Z → X → K → U → ENNReal)
    (h : ∀ z x k u, (∑' w, f ⟨z, x, k, w⟩ u) ≤ g z x k u) :
    (∑' v, ∑' u, f v u) ≤ ∑' z, ∑' x, ∑' k, ∑' u, g z x k u := by
  rw [ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [ENNReal.tsum_comm]
  exact ENNReal.tsum_le_tsum (h z x k)

/-- Regroup the original covariance columns of a fixed colour and
allocation into restored child cutoff products. -/
theorem packet9_covariancePlacement_testedMass_le_restoredProducts
    {D : KernelChart} {m r : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (pivot : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external))
    (owner : Fin (m + 1) → Fin (r + 2)) (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (F : Item5Cutoff) {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (ht : 0 < t) (τ : ℝ) :
    let W := X.sourceWickAddresses Y j false
    let keep := fun _ : List (Option ℕ) => True
    let R := item5RelativeOccurrenceRow W (D.item5PositiveAddressTransport.wick X Y j false m)
      F (Item5AddressFamily.allSegmentsWeight D τ keep) κ b (infraredScale D.shell j) t
    let E := covarianceGroupedEquiv X Y j m pivot
    let L := Item5RootedCutoffColumn.placedEquiv X Y j m pivot
    (∑' (v : Σ z : (∀ i, Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i),
          CovariancePlacementColumn X Y j d (pivot r d) π owner h c z) (u : Pt),
      let read := (L (E ⟨r, d, π, owner, h, c, v⟩).val).original
      R u read * packet9RelativeSourceTest A u read.1) ≤
    ∑' (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i)
      (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
      (mark : Fin h.1.val.toList.length ⊕
        (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length))) (u : Pt),
      let v : Item5BranchRootedLabel d.family m (pivot r d) := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
      let p := (item5PinnedBranchEquiv d.family (pivot r d) owner u).symm (z, x)
      rootedBranchFactor X Y j d (pivot r d) v κ b t τ 0 *
        (∏ i, (∑' a, rootedRequestMass X Y j d (pivot r d) v F κ τ i keep u a)) *
        ∏ i, ‖A i (p.2.val i)‖ₑ := by
  intro W keep R E L
  with_reducible
    exact covariancePlacement_tsum_le
      (fun v u => let read := (L (E ⟨r, d, π, owner, h, c, v⟩).val).original
        R u read * packet9RelativeSourceTest A u read.1) _
      (fun z x mark u => covarianceColumn_atPlacement X Y j A pivot d π owner h c z x mark u F hκ hb ht τ)

/-- An unselected component vanishes on all original columns of its
fixed colour, before any of the ordered tests are summed. -/
theorem packet9_covariancePlacement_testedMass_eq_zero_of_unselected
    {D : KernelChart} {m r : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (pivot : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external))
    (owner : Fin (m + 1) → Fin (r + 2)) (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (F : Item5Cutoff) (κ b t τ : ℝ)
    (hbad : ∀ (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i),
      ¬ ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) :
    let W := X.sourceWickAddresses Y j false
    let keep := fun _ : List (Option ℕ) => True
    let R := item5RelativeOccurrenceRow W (D.item5PositiveAddressTransport.wick X Y j false m)
      F (Item5AddressFamily.allSegmentsWeight D τ keep) κ b (infraredScale D.shell j) t
    let E := covarianceGroupedEquiv X Y j m pivot
    let L := Item5RootedCutoffColumn.placedEquiv X Y j m pivot
    (∑' (v : Σ z : (∀ i, Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i),
          CovariancePlacementColumn X Y j d (pivot r d) π owner h c z) (u : Pt),
      let read := (L (E ⟨r, d, π, owner, h, c, v⟩).val).original
      R u read * packet9RelativeSourceTest A u read.1) = 0 := by
  intro W keep R E L
  refine ENNReal.tsum_eq_zero.mpr fun q => ENNReal.tsum_eq_zero.mpr fun u => ?_
  obtain ⟨z, x, mark, v⟩ := q
  let label : Item5BranchRootedLabel d.family m (pivot r d) := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
  let a := (rootedEquiv (u := 0) (pivot r d)).symm label
  have hh : (E ⟨r, d, π, owner, h, c, z, x, mark, v⟩).val = ⟨r, d, label, v⟩ := rfl
  have hread : (L (E ⟨r, d, π, owner, h, c, z, x, mark, v⟩).val).original =
      originalColumn X Y j d a v :=
    (congrArg (fun q => (L q).original) hh).trans
      (packet9_original_placedEquiv X Y pivot ⟨r, d, label, v⟩)
  have hzero : R u (originalColumn X Y j d a v) = 0 :=
    originalColumn_row_eq_zero_of_unselectedComponent X Y j d (pivot r d) label (hbad z)
      F (Item5AddressFamily.allSegmentsWeight D τ keep) κ b (infraredScale D.shell j) t u v
  rw [hread]
  exact (congrArg (· * packet9RelativeSourceTest A u (originalColumn X Y j d a v).1) hzero).trans (zero_mul _)

end TiltedIsing.Impl.RG.Weak51
end
