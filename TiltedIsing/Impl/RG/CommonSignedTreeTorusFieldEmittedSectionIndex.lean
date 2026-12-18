-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionSectorEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedLiftIndex

/-! # Relative coordinates for the joint emitted-field and image sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

private theorem emittedReflect_add (u v : Pt) :
    selectedPatchFourierCoord (u + v) =
      selectedPatchFourierCoord u + selectedPatchFourierCoord v := by
  ext <;> simp [selectedPatchFourierCoord, add_comm]

private theorem emittedReflect_injective : Function.Injective selectedPatchFourierCoord := by
  intro u v h
  have inv (w : Pt) : selectedPatchFourierCoord (selectedPatchFourierCoord w) = w := by
    ext <;> simp [selectedPatchFourierCoord]
  simpa only [inv] using congrArg selectedPatchFourierCoord h

/-- Pin one outgoing field and keep both source offsets. The first source
was fixed in absolute coordinates, so its offset determines the pin's
translation. The second offset then determines the image. -/
@[expose] def emittedSectionRelativeWord {n : ℕ} (pin : Fin n) (a : Fin n → JetLeg)
    (Γ : AddSubgroup Pt) (e : CoefficientRgEdge)
    (u : {f : CoefficientRgEdge // f.2 = e.2 ∧ anchor f - anchor e ∈ Γ} × (Fin n → Pt)) :
    CorrectionRetainedWord pin 2 :=
  (⟨fun j => (a j, u.2 j - u.2 pin), sub_self _⟩,
    fun j => selectedPatchFourierCoord (([e,u.1.val] : SourceWord).get j).1 - u.2 pin)

theorem emittedSectionRelativeWord_injective {n : ℕ} (pin : Fin n) (a : Fin n → JetLeg)
    (Γ : AddSubgroup Pt) (e : CoefficientRgEdge) :
    Function.Injective (emittedSectionRelativeWord pin a Γ e) := by
  intro u v he
  have hp := congrArg (fun z : CorrectionRetainedWord pin 2 => z.2 0) he
  change selectedPatchFourierCoord e.1 - u.2 pin =
    selectedPatchFourierCoord e.1 - v.2 pin at hp
  have hpin := sub_right_injective hp
  have hf := congrArg (fun z : CorrectionRetainedWord pin 2 => z.2 1) he
  change selectedPatchFourierCoord u.1.val.1 - u.2 pin =
    selectedPatchFourierCoord v.1.val.1 - v.2 pin at hf
  rw [hpin] at hf
  refine Prod.ext (Subtype.ext (Prod.ext
    (emittedReflect_injective (sub_left_injective hf))
    (u.1.property.1.trans v.1.property.1.symm))) (funext fun j => ?_)
  have hx := congrArg (fun z : CorrectionRetainedWord pin 2 => (z.1.val j).2) he
  change u.2 j - u.2 pin = v.2 j - v.2 pin at hx
  rw [hpin] at hx
  exact sub_left_injective hx

/-- The induced source word keeps both marks and their original order,
including when the marks coincide. -/
theorem emittedSectionRelativeWord_sourceWord {n : ℕ} (pin : Fin n) (a : Fin n → JetLeg)
    (Γ : AddSubgroup Pt) (e : CoefficientRgEdge)
    (u : {f : CoefficientRgEdge // f.2 = e.2 ∧ anchor f - anchor e ∈ Γ} × (Fin n → Pt)) :
    List.ofFn (fun j : Fin 2 =>
      (selectedPatchFourierCoord ((emittedSectionRelativeWord pin a Γ e u).2 j), e.2)) =
      ([e,u.1.val] : SourceWord).map (fun f =>
        (f.1 + selectedPatchFourierCoord (-u.2 pin), f.2)) := by
  rw [← List.ofFn_getElem_eq_map]
  congr 1
  funext j
  have hr (w : Pt) : selectedPatchFourierCoord (selectedPatchFourierCoord w) = w := by
    ext <;> simp [selectedPatchFourierCoord]
  change (selectedPatchFourierCoord
      (selectedPatchFourierCoord (([e,u.1.val] : SourceWord).get j).1 - u.2 pin), e.2) = _
  rw [sub_eq_add_neg, emittedReflect_add, hr]
  refine Prod.ext rfl ?_
  fin_cases j
  · rfl
  · exact u.1.property.1.symm

end TiltedIsing.Impl.RG.Packet3

