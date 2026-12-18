-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylThirdStageHistory
public import TiltedIsing.Impl.Interface.ExpandedFootprint

/-! # Old footprints of a complete history over `P` and their relation to expanded footprints

Base component footprints lie on the final reference, the expanded footprint contains the old one
(§3.3.6 [`sec:interface-perturbed-projected-history`], copied to the cylinder of `P`), so that
`Q_r ⊆ W` for the expanded components implies the old-footprint restriction used in the successive
sum (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]: the budget `eq:interface-perturbed-auxiliary-budget` is a sum over histories whose expanded components satisfy `Q_r ⊂ W`). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {φ : Cube → Bool}
  {hφ : IsMonotoneSurface φ}

theorem cylHistoryAssignedFootprint_subset (h : CylTwoStepHistory P φ hφ)
    (d : CylHistoryDefect h) : cylHistoryAssignedFootprint h d ⊆ orientedReferenceFaces φ := by
  rcases d with a | g
  · exact fun q hq => hq.1
  · intro r hr
    obtain ⟨q, hq, hrq⟩ := Set.mem_iUnion₂.mp hr
    rcases hrq with ⟨rfl, -, hφq⟩ | ⟨a, -, hra⟩
    · exact hφq
    · exact hra.1

theorem cylHistoryFootprint_subset (h : CylTwoStepHistory P φ hφ)
    (C : (cylHistoryOverlapGraph h).ConnectedComponent) :
    cylHistoryFootprint h C ⊆ orientedReferenceFaces φ := by
  intro r hr
  obtain ⟨d, _, hr⟩ := Set.mem_iUnion₂.mp hr
  exact cylHistoryAssignedFootprint_subset h d hr

theorem cylInterfaceBaseFootprintComponents_subset (h : CylTwoStepHistory P φ hφ)
    (F : Finset (CylAxisDefect P 2 h.finalSurface))
    (C : (cylInterfaceBaseOverlapGraph h F).ConnectedComponent) :
    (cylInterfaceBaseFootprintComponents h F C).1 ⊆ orientedReferenceFaces φ := by
  intro q hq
  obtain ⟨d, _, hqd⟩ := Set.mem_iUnion₂.mp hq
  rcases d with C' | d
  · exact cylHistoryFootprint_subset h C' hqd
  · exact hqd.1

theorem cylInterfaceReferenceTilingClosure_old_subset (Pset : Set OrientedReferenceFace)
    (hP : Pset ⊆ orientedReferenceFaces φ) :
    Pset ⊆ interfaceReferenceTilingClosure φ (projectedFootprintTriangleSupport Pset) := by
  intro q hq
  refine ⟨hP hq, (plaquetteEdge q.1.1 q.1.2).1, ?_, q, hq, Or.inl rfl⟩
  simp [projectedPlaquetteTriangles]

/-- The expanded footprint contains the entire old footprint (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem cylInterfaceExpandedFootprint_old_subset (X : CylCompleteHistory P φ hφ)
    (C : (cylInterfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    (cylInterfaceBaseFootprintComponents X.lower X.verticalDefects C).1 ⊆
      cylInterfaceExpandedFootprint X C := by
  apply (cylInterfaceReferenceTilingClosure_old_subset _
    (cylInterfaceBaseFootprintComponents_subset X.lower X.verticalDefects C)).trans
  rintro q ⟨hq, v, hv, hS⟩
  exact ⟨hq, v, hv, Or.inl (Or.inl (Or.inl hS))⟩

/-- The old-footprint restriction: every base component has its old footprint (carried to the final
reference) with face orbits in `W`. -/
def CylCompleteHistory.OldFootprintsIn (X : CylCompleteHistory P φ hφ)
    (W : Set (CylOrientedFace P)) : Prop :=
  ∀ C : (cylInterfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent,
    cylOrientedFace P '' (cylInterfaceBaseFootprintComponents X.lower X.verticalDefects C).1 ⊆ W

/-- Expanded footprints in `W` imply old footprints in `W`. -/
theorem CylCompleteHistory.OldFootprintsIn_of_expanded (X : CylCompleteHistory P φ hφ)
    {W : Set (CylOrientedFace P)} (hX : X.ExpandedFootprintsIn W) : X.OldFootprintsIn W :=
  fun C => (Set.image_mono (cylInterfaceExpandedFootprint_old_subset X C)).trans (hX C)

end
end TiltedIsing.Impl.Interface
end
