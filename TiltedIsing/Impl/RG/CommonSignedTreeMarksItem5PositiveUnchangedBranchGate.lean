-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchJoinedProducts

/-! # The component gate of the original untouched branch -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (parent)
open Item5PrimitivePrefix (untouchedBranchWindow)

private theorem component_mem_of_window {D : KernelChart} (j : ℕ)
    (p : Item5RemainderSlot) (F : Item5Cutoff) (a : Item5UnmarkedFieldAddress p.degree p.word)
    (ha : a ∈ untouchedBranchWindow D j p F)
    (i : Fin (a.1.siblings + 1)) :
    a.2.2.2.2 i (Finset.mem_univ i) ∈ Item5CenteredState.selection D j (subword p.word a.2.1 i) := by
  have h₀ := (Finset.mem_filter.mp ha).1
  have h₁ := (Finset.mem_sigma.mp h₀).2
  have h₂ := (Finset.mem_sigma.mp h₁).2
  have h₃ := (Finset.mem_sigma.mp h₂).2
  exact Finset.mem_pi.mp (Finset.mem_product.mp h₃).2 i (Finset.mem_univ i)

private theorem selection_map {D : KernelChart} (j : ℕ) (e : SourceWord) (f : CoefficientRgEdge → CoefficientRgEdge) :
    Item5CenteredState.selection D j (e.map f) =
      Item5CenteredState.selection D j e := by
  cases e with
  | nil => rfl
  | cons a e => simp [Item5CenteredState.selection]

/-- On the original cutoff, an excluded component contributes zero,
for either tag restriction and at every absolute parent anchor. -/
theorem originalColumn_row_eq_zero_of_unselectedComponent
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot)
    (hbad : ¬ ∀ i, v.2.2.2.1 i ∈ Item5CenteredState.selection D j
      ((item5AllocationSlots v.2.1 i).map (v.2.2.2.2.1 i).2))
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (u : Pt) :
    let p₀ := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v
    ∀ i : (p₀.children X j d).Ix,
      item5RelativeOccurrenceRow (X.unchangedWickAddresses j false) (X.unchangedWickTransport j m)
        F w κ b s t u (p₀.originalColumn X j d i) = 0 := by
  intro p₀ i
  let p := p₀.geometry.probeSlot
  let a := p₀.fieldAddress d
  have hnot : a ∉ untouchedBranchWindow D j p F := by
    intro ha
    apply hbad
    intro k
    have hm := component_mem_of_window j p F a ha k
    have hq := @childSlot_eq r m d pivot v 0 k
    have hw := congrArg Item5RemainderSlot.word hq
    have hm' : v.2.2.2.1 k ∈ Item5CenteredState.selection D j
        (item5RootedBranchChildRequest d.family pivot v.2.1 0
          v.2.2.2.2.1 v.2.2.2.2.2 k).word := by
      rw [← hw]
      exact hm
    simp only [item5RootedBranchChildRequest, Item5RemainderSlot.translateSources] at hm'
    rw [selection_map] at hm'
    exact hm'
  have hzero := X.untouchedBranchProbe_translate_zero j p u ⟨a, i⟩ F w
    ((parent d p₀.geometry).weight κ b s t u) hnot
  have hrow := @Item5UntouchedBranchLabel.originalColumn_row_eq D r m X j d p₀ i u F w κ b s t
  have finish {row factor x : ENNReal} (h : row = factor * x) (hx : x = 0) : row = 0 := by
    rw [h, hx, mul_zero]
  with_reducible exact finish hrow hzero

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
