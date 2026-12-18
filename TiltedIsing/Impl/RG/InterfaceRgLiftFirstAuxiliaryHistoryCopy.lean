-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerFamily
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryVerticalStage
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalFamily
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Admissible destination histories for the spin copy -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {S₀ : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S₀)
local notation "Λ" => diagonalLattice S₀.n S₀.Θ₁ S₀.Θ₂

/-- An active lift-first history copies to an actual admissible history on
any vertically active destination matching containing its revised window.
The three periodized stage differences determine the copied history. -/
theorem auxiliaryLiftFirst_historyCopy
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : HoneycombTorusMatching Λ)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S₀)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let N' := N₀.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := X.history.lower.intermediate
    let S := X.history.lower.finalSurface
    let I := X.history.interface
    let φ := auxiliaryReference S₀
    ∃ X : AuxiliaryInterfaceHistory N₀,
      (∀ c, MeetsW W c →
        X.history.lower.intermediate (c - D) = T (c - A) ∧
        X.history.lower.finalSurface (c - D) = S (c - A) ∧
        X.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I X.history.interface ∧
      (∀ c, X.history.lower.finalSurface (c - D) ≠ X.history.lower.intermediate (c - D) ↔
        ∃ d : Λ, let x := c - matchingPeriodHom N' d
          IsWCube W x ∧ S (x - A) ≠ T (x - A)) ∧
      (∀ c, X.history.interface (c - D) ≠ X.history.lower.finalSurface (c - D) ↔
        ∃ d : Λ, let x := c - matchingPeriodHom N' d
          IsWCube W x ∧ I (x - A) ≠ S (x - A)) := by
  intro N₀ N' a b A D W T S I φ
  let G := auxiliaryPeriodMap N₀
  obtain ⟨T', S', hT, hS, ht, hs, hcopy, htDiff, hsDiff, hLowerChange, htId, htSort, hsId, hsSort, ho, hi⟩ :=
    auxiliaryLiftFirst_lowerStageCopy_defectFamilies X P hP root hM hW N₀ rfl hN
      h₃M h₃N height
  obtain ⟨S'', I', _, hI, _, hsort, hicopy, hThirdChange, hsDiff', hiDiff⟩ :=
    auxiliaryLiftFirst_thirdStageCopy_cylInterface X P hP root hM hW
      N₀ rfl hN h₃M h₃N height
  have he : S'' = S' := auxiliaryStageCopy_eq_of_support N' W A D φ S S'' S' hsDiff' hsDiff
  rw [he] at hsort hThirdChange
  obtain ⟨F₀, hF₀, hF₀nonempty, hF₀patch⟩ := ho
  obtain ⟨F₁, hF₁, hF₁nonempty, hF₁patch⟩ := hi
  obtain ⟨F₂, hF₂, hF₂nonempty, hF₂patch⟩ := cylVerticalFamily_of_sorting
    (cylNoVerticalPeriod_auxiliary N₀ h₃N) (cylFiniteIndex_auxiliary N₀ h₃N)
    ⟨hS.1, hS.2.1⟩ hI hs hsort
  let lower : CylTwoStepHistory G (auxiliaryReference N₀) (auxiliaryReference_isMonotone N₀) :=
    { outerDefects := F₀
      outerSupportsNonempty := fun d hd => (hF₀nonempty d hd).1
      outerSeparated := hF₀
      intermediate := T'
      intermediatePeriodic := ⟨hT.1, hT.2.1⟩
      intermediateHmsos := ht
      intermediateIsPatch := hF₀patch.symm
      outerTetris := by
        by_cases h : lozengeCount N₀.n N₀.Θ₁ N₀.Θ₂ N₀.matching 0 = 0
        · exact Or.inr (htId h)
        · exact Or.inl (htSort h)
      innerDefects := F₁
      innerSupportsNonempty := fun d hd => (hF₁nonempty d hd).1
      innerSeparated := hF₁
      finalSurface := S'
      finalPeriodic := ⟨hS.1, hS.2.1⟩
      finalSos := hs
      finalIsPatch := hF₁patch.symm
      innerTetris := by
        by_cases h : lozengeCount N₀.n N₀.Θ₁ N₀.Θ₂ N₀.matching 1 = 0
        · exact Or.inr (hsId h)
        · exact Or.inl (hsSort h).1 }
  let Y : AuxiliaryInterfaceHistory N₀ :=
    { history :=
        { lower := lower
          verticalDefects := F₂
          verticalNonempty := hF₂nonempty
          verticalSeparated := hF₂
          interface := I'
          interfaceAdmissible := hI
          interfaceIsPatch := hF₂patch.symm
          verticalTetris := hsort }
      outerStep := ⟨htId, fun h => ⟨htSort h, fun d hd => (hF₀nonempty d hd).2⟩⟩
      innerStep := ⟨hsId, fun h => ⟨(hsSort h).1, (hsSort h).2, fun d hd => (hF₁nonempty d hd).2⟩⟩
      verticalIdentityOfInactive := fun h => ((Nat.ne_of_gt h₃N) h).elim }
  exact ⟨Y, fun c hc => ⟨(hcopy c hc).1, (hcopy c hc).2, (hicopy c hc).2⟩,
    htDiff, hsDiff, hiDiff, hLowerChange, hThirdChange⟩

end TiltedIsing.Impl.RG
