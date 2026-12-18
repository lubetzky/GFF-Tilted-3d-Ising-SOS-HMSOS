-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerFamily
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerOwners
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalSupport
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalFamily
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # An actual destination history on a common pattern lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- Paired owners have corresponding quotient supports on the anchored
changes of their inverse sorting stage. -/
def AuxiliaryOwnerSupportMatch {L : Type} [AddCommGroup L] {G G' : L →+ Cube}
    (i : Fin 3) {τ τ' : Cube → Bool} (F : Finset (CylAxisDefect G i τ))
    (F' : Finset (CylAxisDefect G' i τ')) (σ : Cube → Bool)
    (W : Set HexVertex) (A D : Cube) : Prop :=
  ∃ e : ↥F ≃ ↥F',
    ∀ (d : ↥F) c, IsWCube W c → σ (c - A) ≠ τ (c - A) →
      ((QuotientAddGroup.mk (axisProjection i (c - A)) : CylAxisSquareTorus G i) ∈ d.val.support ↔
        (QuotientAddGroup.mk (axisProjection i (c - D)) : CylAxisSquareTorus G' i) ∈ (e d).val.support)

/-- The transported lower families and third-stage family are an actual auxiliary history
on a matching containing the block window. The common disagreement condition identifies
the two copies of the lower output. The actual copied families retain the original owner correspondence
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_historyCopy_with_owners
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support)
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
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let φ := auxiliaryReference S₀
    ∃ X : AuxiliaryInterfaceHistory N₀,
      (∀ c, MeetsW W c →
        X.history.lower.intermediate (c - D) = T (c - A) ∧
        X.history.lower.finalSurface (c - D) = S (c - A) ∧
        X.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I X.history.interface ∧
      AuxiliaryOwnerSupportMatch 0 B.val.history.lower.outerDefects
        X.history.lower.outerDefects T W A D ∧
      AuxiliaryOwnerSupportMatch 1 B.val.history.lower.innerDefects
        X.history.lower.innerDefects S W A D ∧
      AuxiliaryOwnerSupportMatch 2 B.val.history.verticalDefects
        X.history.verticalDefects I W A D := by
  intro N₀ N' a b A D W T S I φ
  let G₀ := auxiliaryPeriodMap S₀
  let G := auxiliaryPeriodMap N₀
  obtain ⟨T', S', hT, hS, ht, hs, hcopy, htDiff, hsDiff, _, htId, htSort, hsId, hsSort, ho, hi⟩ :=
    auxiliaryNormalizedBlock_lowerStageCopy_familyEquiv U s B P hP root hM hW N₀ rfl hN
      h₃M h₃N height
  obtain ⟨S'', I', _, hI, _, hsort, hicopy, hiChange, hsDiff', hiDiff⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy_cylInterface_with_support U s B P hP root hM hW
      N₀ rfl hN h₃M h₃N height
  have he : S'' = S' := auxiliaryStageCopy_eq_of_support N' W A D φ S S'' S' hsDiff' hsDiff
  rw [he] at hsort hiChange
  obtain ⟨F₀, hF₀, hF₀nonempty, hF₀patch, e₀, he₀⟩ := ho
  obtain ⟨F₁, hF₁, hF₁nonempty, hF₁patch, e₁, he₁⟩ := hi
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
  let X : AuxiliaryInterfaceHistory N₀ :=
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
  have hlift (c : Cube) (hc : I c ≠ S c) : ∃ d : Λ, IsWCube W (c + G₀ d + A) := by
    by_cases hsφ : S c = φ c
    · exact auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root hW
        I (Or.inr (Or.inr rfl)) c (fun h => hc (h.trans hsφ.symm)) a
    · exact auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root hW
        S (Or.inr (Or.inl rfl)) c hsφ a
  have anchor (c : Cube) (hc : IsWCube W c) : IsWCube W (c - A) := by
    intro j
    rw [sub_eq_add_neg, hexTri_vertical _ _ (by simp [A, a, diagProj])]
    exact hc j
  have shift (c : Cube) : c - A - (D - A) = c - D := by abel
  have owners₂ : AuxiliaryOwnerSupportMatch 2 B.val.history.verticalDefects F₂ I W A D := by
    unfold AuxiliaryOwnerSupportMatch
    as_aux_lemma =>
      exact axisOwners_of_lift 2 W A D B.val.history.verticalDefects
        B.val.history.verticalSeparated B.val.history.verticalNonempty
        B.val.history.interfaceIsPatch.symm F₂ hF₂ hF₂nonempty hF₂patch
        B.val.history.interfaceAdmissible.1 B.val.history.lower.finalPeriodic.1 hlift hiChange
        (fun x y hx hy hx' hy' => by
          have h := auxiliaryNormalizedBlock_thirdSupport_quotientRelations U s B P hP root hM hW
            N' hN (anchor x hx) (anchor y hy) hx' hy' 0 (D - A)
          have projection (c : Cube) : axisProjection 2 c = squareOfCube c := rfl
          simp only [sub_zero, shift] at h
          simp only [projection, auxiliaryPeriodMap, N']
          exact h)
  refine ⟨X, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun c hc => ⟨(hcopy c hc).1, (hcopy c hc).2, (hicopy c hc).2⟩
  · exact htDiff
  · exact hsDiff
  · exact hiDiff
  · change AuxiliaryOwnerSupportMatch 0 B.val.history.lower.outerDefects F₀ T W A D
    exact ⟨e₀, he₀⟩
  · change AuxiliaryOwnerSupportMatch 1 B.val.history.lower.innerDefects F₁ S W A D
    exact ⟨e₁, he₁⟩
  · exact owners₂

/-- The transported lower families and third-stage family are an actual auxiliary history
on a matching containing the block window. The common disagreement condition identifies
the two copies of the lower output. All three copied stages are retained in the conclusion
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_historyCopy
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support)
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
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let φ := auxiliaryReference S₀
    ∃ X : AuxiliaryInterfaceHistory N₀,
      (∀ c, MeetsW W c →
        X.history.lower.intermediate (c - D) = T (c - A) ∧
        X.history.lower.finalSurface (c - D) = S (c - A) ∧
        X.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I X.history.interface := by
  obtain ⟨X, hcopy, hT, hS, hI, _⟩ := auxiliaryNormalizedBlock_historyCopy_with_owners
    U s B P hP root hM hW N hN h₃M h₃N height
  exact ⟨X, hcopy, hT, hS, hI⟩

end TiltedIsing.Impl.RG
