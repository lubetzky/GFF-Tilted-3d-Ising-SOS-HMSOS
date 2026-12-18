-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstCylDefectTranslation
public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistorySector
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageEnds
import TiltedIsing.Impl.Interface.InterfaceTranslateHistory
import TiltedIsing.Impl.Dimers.HmsosPlanarLift
import TiltedIsing.Impl.Tetris.SortingPeriodic

/-! # Spatial translation of the three actual cylinder stages -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {φ : Cube → Bool}
  {hφ : IsMonotoneSurface φ} (u : Cube)

/-- Translating a configuration preserves its ends in any active direction. -/
theorem auxiliaryLiftFirst_fiberEnds_translate {i : Fin 3} {σ : Cube → Bool}
    (h : HasFiberEnds i σ) : HasFiberEnds i (physicalInterfaceCubeTranslate u σ) := by
  change HasFiberEnds i (fun c => σ (c - u))
  simpa only [sub_eq_add_neg] using hasFiberEnds_translate i σ (-u) h

/-- Sorting commutes with spatial translation when the sorting fibers have ends. -/
theorem auxiliaryLiftFirst_tetris_interfaceTranslate {i : Fin 3} {σ : Cube → Bool}
    (h : HasFiberEnds i σ) :
    tetris i (physicalInterfaceCubeTranslate u σ) = physicalInterfaceCubeTranslate u (tetris i σ) := by
  funext c
  change tetris i (fun x => σ (x - u)) c = tetris i σ (c - u)
  simpa only [sub_eq_add_neg] using tetris_translate i σ h (-u) c

private theorem cylSurface_translate {σ : Cube → Bool} (h : CylSurface P σ) :
    CylSurface P (physicalInterfaceCubeTranslate u σ) := by
  refine ⟨?_, hasFiberEndsTwo_iff.mp (auxiliaryLiftFirst_fiberEnds_translate u (hasFiberEndsTwo_iff.mpr h.2))⟩
  intro p c
  change σ (c + P p - u) = σ (c - u)
  rw [add_sub_right_comm, h.1 p]

private theorem translate_sorting_or_identity {i : Fin 3} {σ τ : Cube → Bool}
    (h : tetris i σ = τ ∨ σ = τ) (hend : σ = τ ∨ HasFiberEnds i σ) :
    tetris i (physicalInterfaceCubeTranslate u σ) = physicalInterfaceCubeTranslate u τ ∨
      physicalInterfaceCubeTranslate u σ = physicalInterfaceCubeTranslate u τ := by
  rcases hend with rfl | hend
  · exact Or.inr rfl
  · rcases h with h | rfl
    · exact Or.inl (by rw [auxiliaryLiftFirst_tetris_interfaceTranslate u hend, h])
    · exact Or.inr rfl

/-- Translate the actual patches and configurations in both lower sorting stages. -/
def auxiliaryLiftFirst_translateLowerHistory (X : CylTwoStepHistory P φ hφ)
    (hOuter : ∀ d ∈ X.outerDefects, PlaneNoBubble (axisRotatedConfig 0 d.configuration))
    (hInner : ∀ d ∈ X.innerDefects, PlaneNoBubble (axisRotatedConfig 1 d.configuration))
    (endsOuter : X.intermediate = φ ∨ HasFiberEnds 0 X.intermediate)
    (endsInner : X.finalSurface = X.intermediate ∨ HasFiberEnds 1 X.finalSurface) :
    CylTwoStepHistory P (physicalInterfaceCubeTranslate u φ) (isMonotoneSurface_interfaceTranslate u hφ) where
  outerDefects := auxiliaryLiftFirst_translateDefectFamily P 0 u hOuter
  outerSupportsNonempty d hd :=
    ((auxiliaryLiftFirst_translateDefectFamily_valid P 0 u hOuter X.outerSupportsNonempty
      X.outerSeparated).1 d hd).1
  outerSeparated :=
    (auxiliaryLiftFirst_translateDefectFamily_valid P 0 u hOuter X.outerSupportsNonempty X.outerSeparated).2
  intermediate := physicalInterfaceCubeTranslate u X.intermediate
  intermediatePeriodic := by exact cylSurface_translate u X.intermediatePeriodic
  intermediateHmsos := by
    exact isHMSOSSurface_interfaceTranslate (hasFiberEndsTwo_iff.mpr X.intermediatePeriodic.2) u
      X.intermediateHmsos
  intermediateIsPatch := by
    rw [auxiliaryLiftFirst_translateDefectFamily_patch P 0 u hOuter X.outerSeparated,
      X.intermediateIsPatch]
  outerTetris := by exact translate_sorting_or_identity u X.outerTetris endsOuter
  innerDefects := auxiliaryLiftFirst_translateDefectFamily P 1 u hInner
  innerSupportsNonempty d hd :=
    ((auxiliaryLiftFirst_translateDefectFamily_valid P 1 u hInner X.innerSupportsNonempty
      X.innerSeparated).1 d hd).1
  innerSeparated :=
    (auxiliaryLiftFirst_translateDefectFamily_valid P 1 u hInner X.innerSupportsNonempty X.innerSeparated).2
  finalSurface := physicalInterfaceCubeTranslate u X.finalSurface
  finalPeriodic := by exact cylSurface_translate u X.finalPeriodic
  finalSos := antitoneIn_interfaceTranslate 2 u X.finalSos
  finalIsPatch := by
    rw [auxiliaryLiftFirst_translateDefectFamily_patch P 1 u hInner X.innerSeparated,
      X.finalIsPatch]
  innerTetris := by exact translate_sorting_or_identity u X.innerTetris endsInner

/-- Translate the complete cylinder history, including its exact vertical inverse step. -/
def auxiliaryLiftFirst_translateCompleteHistory (X : CylCompleteHistory P φ hφ)
    (hOuter : ∀ d ∈ X.lower.outerDefects, PlaneNoBubble (axisRotatedConfig 0 d.configuration))
    (hInner : ∀ d ∈ X.lower.innerDefects, PlaneNoBubble (axisRotatedConfig 1 d.configuration))
    (endsOuter : X.lower.intermediate = φ ∨ HasFiberEnds 0 X.lower.intermediate)
    (endsInner : X.lower.finalSurface = X.lower.intermediate ∨ HasFiberEnds 1 X.lower.finalSurface) :
    CylCompleteHistory P (physicalInterfaceCubeTranslate u φ) (isMonotoneSurface_interfaceTranslate u hφ) where
  lower := auxiliaryLiftFirst_translateLowerHistory u X.lower hOuter hInner endsOuter endsInner
  verticalDefects := auxiliaryLiftFirst_translateDefectFamily P 2 u
    (fun d _ => d.periodicBubbleFree.2)
  verticalNonempty d hd :=
    ((auxiliaryLiftFirst_translateDefectFamily_valid P 2 u (fun d _ => d.periodicBubbleFree.2)
      X.verticalNonempty X.verticalSeparated).1 d hd).1
  verticalSeparated :=
    (auxiliaryLiftFirst_translateDefectFamily_valid P 2 u (fun d _ => d.periodicBubbleFree.2)
      X.verticalNonempty X.verticalSeparated).2
  interface := physicalInterfaceCubeTranslate u X.interface
  interfaceAdmissible := auxiliaryLiftFirst_cylInterface_translate P u X.interfaceAdmissible
  interfaceIsPatch := by
    change physicalInterfaceCubeTranslate u X.interface =
      combineCylAxisDefectFamily P 2 (physicalInterfaceCubeTranslate u X.lower.finalSurface) _ _
    rw [auxiliaryLiftFirst_translateDefectFamily_patch P 2 u (fun d _ => d.periodicBubbleFree.2)
      X.verticalSeparated, X.interfaceIsPatch]
  verticalTetris := by
    change tetris 2 (physicalInterfaceCubeTranslate u X.interface) =
      physicalInterfaceCubeTranslate u X.lower.finalSurface
    rw [auxiliaryLiftFirst_tetris_interfaceTranslate u (hasFiberEndsTwo_iff.mpr X.interfaceAdmissible.2.1), X.verticalTetris]

section Energy

variable (P)

/-- Disagreeing bond orbits are shifted bijectively by a spatial translation. -/
theorem auxiliaryLiftFirst_cylEnergy_translate (σ : Cube → Bool) :
    cylEnergy P (physicalInterfaceCubeTranslate u σ) = cylEnergy P σ := by
  let e : (Cube ⧸ P.range) × Fin 3 ≃ (Cube ⧸ P.range) × Fin 3 :=
    (Equiv.addRight (QuotientAddGroup.mk u)).prodCongr (Equiv.refl _)
  let q : Bond → (Cube ⧸ P.range) × Fin 3 := fun b => (QuotientAddGroup.mk b.1, b.2)
  have changed (b : Bond) :
      physicalInterfaceCubeTranslate u σ b.1 ≠
        physicalInterfaceCubeTranslate u σ (b.1 + TiltedIsing.unitVec b.2) ↔
      σ (b.1 - u) ≠ σ (b.1 - u + TiltedIsing.unitVec b.2) := by
    change σ (b.1 - u) ≠ σ (b.1 + TiltedIsing.unitVec b.2 - u) ↔ _
    rw [add_sub_right_comm]
  have shift (b : Bond) : q (b.1 + u, b.2) = e (q b) := by
    change ((QuotientAddGroup.mk (b.1 + u) : Cube ⧸ P.range), b.2) =
      (QuotientAddGroup.mk b.1 + QuotientAddGroup.mk u, b.2)
    rw [QuotientAddGroup.mk_add]
  have h :
      q '' {b : Bond | physicalInterfaceCubeTranslate u σ b.1 ≠
          physicalInterfaceCubeTranslate u σ (b.1 + TiltedIsing.unitVec b.2)} =
      e '' (q '' {b : Bond | σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)}) := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hb' := (changed b).mp hb
      refine ⟨q (b.1 - u, b.2), ⟨(b.1 - u, b.2), hb', rfl⟩, ?_⟩
      rw [← shift]
      simp only [sub_add_cancel]
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨(b.1 + u, b.2), (changed (b.1 + u, b.2)).mpr ?_, shift b⟩
      change σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) at hb
      simpa only [add_sub_cancel_right] using hb
  unfold cylEnergy
  change (q '' _).ncard = (q '' _).ncard
  rw [h, Set.ncard_image_of_injective _ e.injective]

end Energy

end
end TiltedIsing.Impl.Interface
