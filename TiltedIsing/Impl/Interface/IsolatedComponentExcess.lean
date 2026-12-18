-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ExpandedFootprint

/-! # The retained-defect allocation of an isolated base component

§3.3.3 [`sec:interface-components`]; the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]. Flattening the
lower overlap components counts each retained first- and second-stage
defect exactly once. This establishes the allocation identity; the
energy of the raw isolated reconstruction is a further obligation.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

/-- Summing selected fibers of a finite map counts each selected
member exactly once. -/
theorem sum_selected_fibers {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (s : Set β) (e : α → ℝ) :
    (∑ b : β, if b ∈ s then ∑ a : α, if f a = b then e a else 0 else 0) =
      ∑ a : α, if f a ∈ s then e a else 0 := by
  have he (b : β) :
      (if b ∈ s then ∑ a : α, if f a = b then e a else 0 else 0) =
        ∑ a : α, if f a = b then (if f a ∈ s then e a else 0) else 0 := by
    by_cases hb : b ∈ s
    · rw [if_pos hb]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : f a = b <;> simp [ha, hb]
    · rw [if_neg hb]
      symm
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : f a = b <;> simp [ha, hb]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The allocation in a base component is exactly the sum of its
retained outer, inner and vertical defect excesses. Lower defects are
selected by their actual lower component's membership in the base
component. No total-history or isolated-energy identity is a premise. -/
theorem interfaceBaseComponentExcess_eq_retained
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2 =
      (∑ a : HistoryOuterDefect X.lower,
        if interfaceLowerBaseObject X.lower X.verticalDefects (Sum.inl a) ∈ C.supp then
          (TiltedIsing.isingEnergy n a.val.configuration : ℝ) -
            TiltedIsing.isingEnergy n φ.1 else 0) +
      (∑ g : HistoryInnerDefect X.lower,
        if interfaceLowerBaseObject X.lower X.verticalDefects (Sum.inr g) ∈ C.supp then
          (TiltedIsing.isingEnergy n g.val.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.intermediate else 0) +
      (∑ d : ↥X.verticalDefects,
        if Sum.inr d ∈ C.supp then
          (TiltedIsing.isingEnergy n d.val.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.finalSurface else 0) := by
  let s : Set (historyOverlapGraph X.lower).ConnectedComponent :=
    {B | Sum.inl B ∈ C.supp}
  have hsum := sum_selected_fibers
    (historyOverlapGraph X.lower).connectedComponentMk s (historyDefectExcess X.lower)
  have hf : (∑ B : (historyOverlapGraph X.lower).ConnectedComponent,
      if Sum.inl B ∈ C.supp then historyComponentExcess X.lower B else 0) =
      ∑ a : HistoryDefect X.lower,
        if interfaceLowerBaseObject X.lower X.verticalDefects a ∈ C.supp then
          historyDefectExcess X.lower a else 0 := by
    simpa only [s, Set.mem_setOf_eq, historyComponentExcess,
      SimpleGraph.ConnectedComponent.mem_supp_iff, interfaceLowerBaseObject] using hsum
  change (∑ d : InterfaceBaseObject X.lower X.verticalDefects,
    if d ∈ C.supp then interfaceBaseObjectExcess X.lower X.verticalDefects d else 0) = _
  rw [Fintype.sum_sum_type]
  change (∑ B : (historyOverlapGraph X.lower).ConnectedComponent,
    if Sum.inl B ∈ C.supp then historyComponentExcess X.lower B else 0) + _ = _
  rw [hf, Fintype.sum_sum_type]
  rfl

end
end TiltedIsing.Impl.Interface
