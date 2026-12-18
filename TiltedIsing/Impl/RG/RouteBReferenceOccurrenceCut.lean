-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedShapeFibre
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedLogOrder

/-! # The grouped retained subset of a positive Route B occurrence -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Each positive generating shape has a unique grouped retained cut.
The input word is unchanged, and the ordered pick and the grouped cut
use the same sets of exterior fields. -/
theorem packet9RouteB_occurrence_existsUnique_groupedCut
    {f m : ℕ} {out : Fin f → SelectedPlaneLeg}
    (d : SelectedPlaneShape (m := m) out) (hf : 0 < f) :
    let p : Fin (d.r+1) → SelectedScalarInputWord :=
      fun i => ⟨⟨d.fields i, d.fields_even i, d.fields_positive i⟩, d.legs i⟩
    ∃! cut : FiniteWindowPositiveCut p,
      let K := finiteWindowGroupedCut p cut
      K.pairs = d.q ∧ K.degree = f ∧
        ∀ i l, l ∈ cut.val i ↔ blockKind (d.pick.symm ⟨i,l⟩) = 2 := by
  intro p
  obtain ⟨K, hPairs, hDegree, hSlots⟩ :=
    finiteWindowRetainedSubset_of_occurrencePick d.fields_even hf
      (fun i l => (d.legs i l).1) d.pick d.black d.white
  let cut : FiniteWindowPositiveCut p := ⟨K.slots, K.positive, K.balanced⟩
  have hK : finiteWindowGroupedCut p cut = K := by
    cases K
    rfl
  refine ⟨cut, ⟨?_, ?_, hSlots⟩, ?_⟩
  · exact (congrArg NativePositionRetainedSubset.pairs hK).trans hPairs
  · exact (congrArg NativePositionRetainedSubset.degree hK).trans hDegree
  · intro cut' h
    apply Subtype.ext
    funext i
    ext l
    exact (h.2.2 i l).trans (hSlots i l).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
