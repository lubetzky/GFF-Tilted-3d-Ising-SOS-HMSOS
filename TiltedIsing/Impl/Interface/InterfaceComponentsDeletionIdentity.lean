-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceComponentsDeletionGraph

/-! # Exact lower data in component deletion

The public deletion clause records the retained outer/intermediate/final states, vertical family,
interface, and excess. This companion result also exposes the retained inner-family identity,
needed to transport the complete base-vertex graph to the canonical selected history.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

private theorem twoStepHistory_eq_of_stage_data
    (H₁ H₂ : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hOuter : H₁.outerDefects = H₂.outerDefects)
    (hIntermediate : H₁.intermediate = H₂.intermediate)
    (hInner : HEq H₁.innerDefects H₂.innerDefects)
    (hFinal : H₁.finalSurface = H₂.finalSurface) : H₁ = H₂ := by
  cases H₁
  cases H₂
  simp_all

/-- A canonical witness of independent deletion, with its retained lower inner defects identified
by heterogeneous equality as well as its reference surfaces and third-stage family.
-/
theorem interfaceComponents_independentDeletion_innerData
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    ∃ Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      Y.lower.outerDefects = interfaceRetainedOuterDefects X.lower X.verticalDefects keep ∧
      Y.lower.intermediate = interfaceRestrictedIntermediate X.lower X.verticalDefects keep ∧
      HEq Y.lower.innerDefects
        (sosSelectedRebasedInnerFamily X.lower (interfaceComponents_keepLower X keep)) ∧
      Y.lower.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep ∧
      HEq Y.verticalDefects (interfaceComponents_rebasedRetainedVerticalFamily X keep) ∧
      Y.interface = interfaceRestrictedInterface X keep ∧
      Y.excess =
        (∑ a ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n a.configuration : ℝ) -
            TiltedIsing.isingEnergy n φ.1)) +
        (∑ g ∈ interfaceRetainedInnerDefects X.lower X.verticalDefects keep,
          ((TiltedIsing.isingEnergy n g.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.intermediate)) +
        ∑ d ∈ interfaceRetainedVerticalDefects X keep,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n X.lower.finalSurface) := by
  classical
  let h' : twoStepHistory n Θ₁ Θ₂ φ hφ :=
    Classical.choose (interfaceComponents_lowerDeletion X keep)
  have h'fields := Classical.choose_spec (interfaceComponents_lowerDeletion X keep)
  have hfinal : h'.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep :=
    h'fields.2.2.2.1
  let lower' : twoStepHistory n Θ₁ Θ₂ φ hφ := {
    outerDefects := h'.outerDefects
    outerSupportsNonempty := h'.outerSupportsNonempty
    outerSeparated := h'.outerSeparated
    intermediate := h'.intermediate
    intermediatePeriodic := h'.intermediatePeriodic
    intermediateHmsos := h'.intermediateHmsos
    intermediateIsPatch := h'.intermediateIsPatch
    outerTetris := h'.outerTetris
    innerDefects := h'.innerDefects
    innerSupportsNonempty := h'.innerSupportsNonempty
    innerSeparated := h'.innerSeparated
    finalSurface := interfaceRestrictedOutput X.lower X.verticalDefects keep
    finalPeriodic := by
      obtain ⟨M, hM⟩ := h'.finalPeriodic
      exact ⟨M, by rw [← hfinal]; exact hM⟩
    finalSos := by
      change AntitoneIn 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep)
      rw [← hfinal]
      exact h'.finalSos
    finalIsPatch := by
      rw [← hfinal]
      exact h'.finalIsPatch
    innerTetris := by
      rw [← hfinal]
      exact h'.innerTetris
  }
  let F := interfaceComponents_rebasedRetainedVerticalFamily X keep
  let hF := interfaceComponents_rebasedRetainedVerticalFamily_separated X keep
  have hreferenceCarrier : interfaceRestrictedOutput X.lower X.verticalDefects keep ∈
      TiltedIsing.tiltedConfigs n Θ₁ Θ₂ h'.finalPeriodic.choose := by
    rw [← hfinal]
    exact h'.finalPeriodic.choose_spec
  have hreferenceMono : AntitoneIn 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep) := by
    change AntitoneIn 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep)
    rw [← hfinal]
    exact h'.finalSos
  have hfixOutput : tetris 2 (interfaceRestrictedOutput X.lower X.verticalDefects keep) =
      interfaceRestrictedOutput X.lower X.verticalDefects keep :=
    axisConfigTetris_eq_self_of_antitone 2 h'.finalPeriodic.choose
      (interfaceRestrictedOutput X.lower X.verticalDefects keep) hreferenceCarrier hreferenceMono
  have hTetris := combineAxisDefectFamily_tetrisImage 2
    ⟨interfaceRestrictedOutput X.lower X.verticalDefects keep,
      ⟨h'.finalPeriodic.choose, hreferenceCarrier⟩⟩ F hF hfixOutput
    (fun d hd => d.tetrisImage)
  have hpatch := interfaceComponents_rebasedRetainedVerticalFamily_patch_eq X keep
  obtain ⟨M, hcfg, hbubble⟩ := interfaceComponents_rebasedRetainedInterface_admissible X keep
  have houter := h'fields.1
  have hintermediate := h'fields.2.1
  have hinner := h'fields.2.2.1
  have hLowerExcess := h'fields.2.2.2.2.2
  let Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ := {
    lower := lower'
    verticalDefects := F
    verticalNonempty := interfaceComponents_rebasedRetainedVerticalFamily_nonempty X keep
    verticalSeparated := hF
    interface := interfaceRestrictedInterface X keep
    interfaceAdmissible := ⟨M, hcfg, hbubble⟩
    interfaceIsPatch := hpatch.symm
    verticalTetris := by
      rw [← hpatch]
      exact hTetris
  }
  refine ⟨Y, ?_, ?_, ?_, rfl, ?_, rfl, ?_⟩
  · simpa [Y, lower', h'] using houter
  · simpa [Y, lower', h'] using hintermediate
  · change HEq h'.innerDefects
      (sosSelectedRebasedInnerFamily X.lower (interfaceComponents_keepLower X keep))
    exact hinner
  · rfl
  · simpa [Y, CompleteInterfaceHistory.excess] using
      interfaceComponents_restrictedEnergy_eq_retainedStageSums X keep

/-- The complete-history deletion witness has the canonical selected lower state. -/
theorem interfaceComponents_independentDeletion_lowerEq
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    ∃ Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      Y.lower = interfaceComponents_deletedLowerHistory X keep ∧
      HEq Y.verticalDefects (interfaceComponents_rebasedRetainedVerticalFamily X keep) := by
  obtain ⟨Y, houter, hintermediate, hinner, hfinal, hvertical, -, -⟩ :=
    interfaceComponents_independentDeletion_innerData X keep
  let H := sosSelectedTwoStepHistory X.lower (interfaceComponents_keepLower X keep)
  have houter' : Y.lower.outerDefects = H.outerDefects := by
    calc
      Y.lower.outerDefects = interfaceRetainedOuterDefects X.lower X.verticalDefects keep := houter
      _ = sosSelectedOuterSubfamily X.lower (interfaceComponents_keepLower X keep) :=
        interfaceComponents_retainedOuter_eq_sosSelected X keep
      _ = H.outerDefects := rfl
  have hintermediate' : Y.lower.intermediate = H.intermediate := by
    calc
      Y.lower.intermediate = interfaceRestrictedIntermediate X.lower X.verticalDefects keep :=
        hintermediate
      _ = sosSelectedIntermediate X.lower (interfaceComponents_keepLower X keep) :=
        interfaceComponents_restrictedIntermediate_eq_sosSelected X keep
      _ = H.intermediate := rfl
  have hinner' : HEq Y.lower.innerDefects H.innerDefects := by
    change HEq Y.lower.innerDefects
      (sosSelectedRebasedInnerFamily X.lower (interfaceComponents_keepLower X keep))
    exact hinner
  have hfinal' : Y.lower.finalSurface =
      (interfaceComponents_deletedLowerHistory X keep).finalSurface := by
    calc
      Y.lower.finalSurface = interfaceRestrictedOutput X.lower X.verticalDefects keep := hfinal
      _ = (interfaceComponents_deletedLowerHistory X keep).finalSurface := rfl
  let E := interfaceComponents_deletedLowerHistory X keep
  have hEouter : E.outerDefects = H.outerDefects := rfl
  have hEintermediate : E.intermediate = H.intermediate := rfl
  have hEinner : HEq E.innerDefects H.innerDefects := HEq.rfl
  have hYE : Y.lower = E :=
    twoStepHistory_eq_of_stage_data Y.lower E
      (houter'.trans hEouter.symm)
      (hintermediate'.trans hEintermediate.symm)
      (hinner'.trans hEinner.symm)
      hfinal'
  exact ⟨Y, hYE, hvertical⟩

end
end TiltedIsing.Impl.Interface

end
