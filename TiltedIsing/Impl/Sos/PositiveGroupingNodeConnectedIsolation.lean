-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeInsertionInverse

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Isolating the sole component of an already connected history leaves that history
unchanged, including its actual defect states (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
theorem sosGrouping_connectedIsolation_eq
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (hc : (historyOverlapGraph h).Connected)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    sosSelectedTwoStepHistory h (fun D => D = C) = h := by
  letI : Subsingleton (historyOverlapGraph h).ConnectedComponent :=
    hc.preconnected.subsingleton_connectedComponent
  let keep := fun D => D = C
  let h' := sosSelectedTwoStepHistory h keep
  have hout : h'.outerDefects = h.outerDefects := by
    change sosSelectedOuterSubfamily h keep = h.outerDefects
    ext d
    simp only [sosSelectedOuterSubfamily, Finset.mem_filter, keep]
    constructor
    · exact And.left
    · intro hd
      exact ⟨hd, hd, Subsingleton.elim _ _⟩
  have hH : h'.intermediate = h.intermediate := by
    exact h'.intermediateIsPatch.trans
      ((sosGrouping_axisPatch_congr _ _ _ _ hout).trans h.intermediateIsPatch.symm)
  have hstate (g : SosSelectedInnerIndex h keep) :
      HEq (sosSelectedInnerRebaseIndex h keep g) g.1.1 := by
    apply sosGrouping_innerDefect_heq_of_supported_values hH
    · rfl
    · intro c hcg
      exact sosSelectedInnerRebaseIndex_eq_on_support h keep g c hcg
  apply sosGrouping_history_ext h' h hout hH
  apply sosGrouping_innerFamily_heq_of_stateMatches hH
  · intro d hd
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨g.1.1, g.1.2, hstate g⟩
  · intro d hd
    let g : SosSelectedInnerIndex h keep := ⟨⟨d, hd⟩, Subsingleton.elim _ _⟩
    exact ⟨_, Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩, hstate g⟩

/-- Regard a genuine one-component coefficient history as an independent source component.
The stored host is the component history itself, with its sole overlap component. -/
noncomputable def sosGrouping_componentOfConnected
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (hc : (historyOverlapGraph h).Connected) :
    SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ :=
  ⟨h, (historyOverlapGraph h).connectedComponentMk (Classical.choice hc.nonempty)⟩

theorem sosGrouping_componentOfConnected_history
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (hc : (historyOverlapGraph h).Connected) :
    sosIndependentHistoryComponentHistory (sosGrouping_componentOfConnected h hc) = h :=
  sosGrouping_connectedIsolation_eq h hc _

end TiltedIsing.Impl.Sos

end
