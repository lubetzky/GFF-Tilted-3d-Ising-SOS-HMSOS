-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestTuple

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChannel
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestSibling

/-! # The original branch component gate at fixed relative requests -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- An unselected component kills every occurrence at the complete
rooted label. Selection is decided on the relative child words,
independently of the later sums over child anchors. -/
theorem originalColumn_row_eq_zero_of_unselectedComponent
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot)
    (hbad : ¬ ∀ i, v.2.2.2.1.1 i ∈ Item5CenteredState.selection D j
      ((item5AllocationSlots v.2.1 i).map (v.2.2.2.2.1 i).2))
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (u : Pt) :
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    ∀ i : (childFamily X Y j d a₀).Ix,
      item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
        (D.item5PositiveAddressTransport.wick X Y j false m) F w κ b s t u
        (originalColumn X Y j d a₀ i) = 0 := by
  intro a₀ i
  let a := (rootedEquiv (u := u) pivot).symm v
  have hselection (i : Fin (r + 2)) :
      Item5CenteredState.selection D j (rootedChildSlot d pivot v i u).word =
      Item5CenteredState.selection D j ((item5AllocationSlots v.2.1 i).map (v.2.2.2.2.1 i).2) := by
    unfold Item5CenteredState.selection
    change (if D.loc = .sine ∧ j ≠ 0 ∧
        (((item5AllocationSlots v.2.1 i).map (v.2.2.2.2.1 i).2).map _) = []
      then Item5InputComponent.all else {.regular}) = _
    simp only [List.map_eq_nil_iff]
  have hfalse : ¬ ∀ i, v.2.2.2.1.1 i ∈
      Item5CenteredState.selection D j (rootedChildSlot d pivot v i u).word := by
    intro h
    exact hbad fun i => hselection i ▸ h i
  have hzero (p : (childFamily X Y j d a).Ix) :
      X.sourceWickProbeMass Y F j false a.probeSlot ⟨fieldAddress d a, p⟩ w
        ((parent d a₀).weight κ b s t u) = 0 := by
    have heq := rooted_probeMass_eq X Y F j d pivot v w ((parent d a₀).weight κ b s t u) p
    have hz {P Q R : Prop} [Decidable (P ∧ Q ∧ R)] (hR : ¬ R) (x : ENNReal) :
        (if P ∧ Q ∧ R then x else 0) = 0 := ite_eq_right (fun h => hR h.2.2)
    exact heq.trans (hz hfalse _)
  have hrow := originalColumn_row_eq_rootedRequest X Y j d pivot v u i F w κ b s t
  have finish {row factor a : ENNReal} (h : row = factor * a) (ha : a = 0) : row = 0 := by
    rw [h, ha, mul_zero]
  with_reducible exact finish hrow (hzero _)

/-- In the plain chart and at the initial shell the surviving component
has no displaced slot. At positive sine shells the signed centered
channel uses its supplied displacement control. -/
theorem inheritedComponent_axes_of_selected {D : KernelChart} {r m j : ℕ}
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (z : (i : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (α : Fin (d.pairs + d.pairs + d.external) → JetLeg)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) :
    D.loc = .sine ∧ 0 < j ∨ ∀ i,
      (item5CenteredChild d.family d.mask ((Item5CenteredState.localState D).component H Γ
        ((item5AllocationSlots owner i).map (z i).2) (c i)) i (fun i => (α i, 0))).1 = none := by
  by_cases h : D.loc = .sine ∧ 0 < j
  · exact Or.inl h
  · refine Or.inr fun i => ?_
    have hn : ¬ (D.loc = .sine ∧ j ≠ 0 ∧ ((item5AllocationSlots owner i).map (z i).2) = []) :=
      fun he => h ⟨he.1, Nat.pos_of_ne_zero he.2.1⟩
    have hi : c i = .regular := by
      simpa only [Item5CenteredState.selection, ite_eq_right hn, Finset.mem_singleton] using hc i
    rw [hi]
    rfl

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
