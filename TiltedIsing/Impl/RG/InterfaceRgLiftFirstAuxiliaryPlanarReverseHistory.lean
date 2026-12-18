-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarReverseAdmissible
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerFamily
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalFamily

/-! # Actual cylindrical history recovered from a planar lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S
local notation "ρ" => auxiliaryReference S

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The finite planar history on an embedded enlarged window defines an
-- actual cylindrical history with separated, nonempty defect supports.
-- Its three cylindrical spin fields are exactly their periodizations.
theorem auxiliaryLiftFirst_planarHistory_has_periodization
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (hM : P.ContainedIn S.planeMatching) (root : P.liftSupport)
    (ht : P.componentStabilizer root = ⊥)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = ρ c)
    (hH : ∀ c, H.lower.intermediate.val c ≠ φ.spin c ∨
      H.lower.finalState.val c ≠ φ.spin c ∨ H.interface.val c ≠ φ.spin c →
      IsWCube (P.liftComponent root) c)
    (hW : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
      P.liftComponent root) :
    ∃ X : AuxiliaryInterfaceHistory S,
      X.history.lower.intermediate = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.intermediate ∧
      X.history.lower.finalSurface = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.finalState ∧
      X.history.interface = auxiliaryLiftFirstPeriodizeStage G ρ φ.spin ⟨H.interface.val, H.interface_relative_finite⟩ := by
  let T := auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.intermediate
  let F := auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.finalState
  let I := auxiliaryLiftFirstPeriodizeStage G ρ φ.spin ⟨H.interface.val, H.interface_relative_finite⟩
  obtain ⟨hT, hF, _⟩ := auxiliaryLiftFirst_planarHistory_periodized_surfaces S h₃ H
  obtain ⟨hTId, hTSort, hFId, hFSort, hISort⟩ :=
    auxiliaryLiftFirst_planarHistory_periodized_sorting h₃ P hP hM root ht H hφ hH hW
  have hI := (auxiliaryLiftFirst_planarHistory_periodized_admissible h₃ P hP hM root ht H hφ hH hW).1
  have hRef : CylSurface G ρ := ⟨auxiliaryReference_periodic S, auxiliaryReference_hasVerticalEnds S h₃⟩
  have hmRef := antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S)
  have hTmon (i : Fin 3) (hi : AntitoneIn i H.lower.intermediate.val) : AntitoneIn i T :=
    auxiliaryLiftFirst_periodizeStage_antitone P root ht H.lower.intermediate hφ
      (fun c hc => hH c (Or.inl hc)) i hi
  have hmT₁ := hTmon 1 H.lower.spinConstraints.2.2.1
  have hmT₂ := hTmon 2 H.lower.spinConstraints.2.2.2.1
  have hmF₂ : AntitoneIn 2 F := auxiliaryLiftFirst_periodizeStage_antitone P root ht H.lower.finalState hφ
    (fun c hc => hH c (Or.inr (Or.inl hc))) 2 H.lower.spinConstraints.2.2.2.2
  obtain ⟨D₀, hD₀, hn₀, hp₀⟩ := auxiliaryLiftFirst_lowerFamily_of_sorted h₃ 0 (by decide)
    hT hRef hmT₂ (hmRef 2) (hmRef 0) hTId hTSort
  obtain ⟨D₁, hD₁, hn₁, hp₁⟩ := auxiliaryLiftFirst_lowerFamily_of_sorted h₃ 1 (by decide)
    hF hT hmF₂ hmT₂ hmT₁ hFId (fun hi => (hFSort hi).1)
  obtain ⟨D₂, hD₂, hn₂, hp₂⟩ := cylVerticalFamily_of_sorting
    (cylNoVerticalPeriod_auxiliary S h₃) (cylFiniteIndex_auxiliary S h₃) hF hI hmF₂ hISort
  let L : CylTwoStepHistory G ρ (auxiliaryReference_isMonotone S) :=
    { outerDefects := D₀
      outerSupportsNonempty := fun d hd => (hn₀ d hd).1
      outerSeparated := hD₀
      intermediate := T
      intermediatePeriodic := hT
      intermediateHmsos := ⟨isGraphConfiguration_of_antitone2_ends hmT₂ hT.2,
        columnHeight_antitone_x2 T (hasFiberEndsTwo_iff.mpr hT.2) hmT₁⟩
      intermediateIsPatch := hp₀.symm
      outerTetris := by
        by_cases h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 0 = 0
        · exact Or.inr (hTId h)
        · exact Or.inl (hTSort h)
      innerDefects := D₁
      innerSupportsNonempty := fun d hd => (hn₁ d hd).1
      innerSeparated := hD₁
      finalSurface := F
      finalPeriodic := hF
      finalSos := hmF₂
      finalIsPatch := hp₁.symm
      innerTetris := by
        by_cases h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 = 0
        · exact Or.inr (hFId h)
        · exact Or.inl (hFSort h).1 }
  let X : AuxiliaryInterfaceHistory S :=
    { history :=
        { lower := L
          verticalDefects := D₂
          verticalNonempty := hn₂
          verticalSeparated := hD₂
          interface := I
          interfaceAdmissible := hI
          interfaceIsPatch := hp₂.symm
          verticalTetris := hISort }
      outerStep := ⟨hTId, fun h => ⟨hTSort h, fun d hd => (hn₀ d hd).2⟩⟩
      innerStep := ⟨hFId, fun h => ⟨(hFSort h).1, (hFSort h).2, fun d hd => (hn₁ d hd).2⟩⟩
      verticalIdentityOfInactive := fun h => (h₃.ne' h).elim }
  exact ⟨X, rfl, rfl, rfl⟩

end
end TiltedIsing.Impl.RG
