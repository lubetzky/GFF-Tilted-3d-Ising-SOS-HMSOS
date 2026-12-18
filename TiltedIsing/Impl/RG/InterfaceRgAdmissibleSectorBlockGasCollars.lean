-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockCollarPeriods
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockHistoryFaces
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorActivity

/-! # Owner collar membership of copied marked-gas histories -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The block transported from an actual marked gas configuration preserves
excess, projected stage changes, face orientation on the common lift, and
the membership of each paired owner collar on anchored transverse squares (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlock_copy_collarMembership
    (h₃M : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (B : AuxiliaryNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hWin : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (N : HoneycombTorusMatching Λ) (hTiles : auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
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
    let agrees (σ τ : Cube → Bool) := ∀ f : OrientedReferenceFace,
      (∃ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) →
        ((interfaceTranslateBond (-A) f.1, f.2) ∈ orientedReferenceFaces σ ↔
          (interfaceTranslateBond (-D) f.1, f.2) ∈ orientedReferenceFaces τ)
    ∃ X : AuxiliaryInterfaceHistory N₀,
      (∀ c, MeetsW W c →
        X.history.lower.intermediate (c - D) = T (c - A) ∧
        X.history.lower.finalSurface (c - D) = S (c - A) ∧
        X.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I X.history.interface ∧
      X.history.excess = B.val.history.excess ∧
      (quotientHex Λ '' projectCubeSet {c | T c ≠ φ c} =
        quotientHex Λ '' projectCubeSet {c | X.history.lower.intermediate c ≠ auxiliaryReference N₀ c}) ∧
      (quotientHex Λ '' projectCubeSet {c | S c ≠ φ c} =
        quotientHex Λ '' projectCubeSet {c | X.history.lower.finalSurface c ≠ auxiliaryReference N₀ c}) ∧
      (quotientHex Λ '' projectCubeSet {c | I c ≠ φ c} =
        quotientHex Λ '' projectCubeSet {c | X.history.interface c ≠ auxiliaryReference N₀ c}) ∧
      agrees φ (auxiliaryReference N₀) ∧
      agrees T X.history.lower.intermediate ∧
      agrees S X.history.lower.finalSurface ∧
      agrees I X.history.interface ∧
      (∃ e : ↥B.val.history.lower.outerDefects ≃ ↥X.history.lower.outerDefects,
        AuxiliaryOwnerCollarMatch 0 e T W A D ∧ ownerCollarMembershipAgrees 0 e T W A D) ∧
      (∃ e : ↥B.val.history.lower.innerDefects ≃ ↥X.history.lower.innerDefects,
        AuxiliaryOwnerCollarMatch 1 e S W A D ∧ ownerCollarMembershipAgrees 1 e S W A D) ∧
      (∃ e : ↥B.val.history.verticalDefects ≃ ↥X.history.verticalDefects,
        AuxiliaryOwnerCollarMatch 2 e I W A D ∧ ownerCollarMembershipAgrees 2 e I W A D) := by
  intro N₀ N' a b A D W T S I φ agrees
  have hW := auxiliaryGas_historyBlock_window_subset U s t g B hB P hWin
  have h₃N : AuxiliarySectorVerticalActive N₀ :=
    auxiliaryGasPattern_verticalActive_of_block U s t h₃M g B hB N hTiles
  obtain ⟨X, hcopy, hT, hS, hI, h₀, h₁, h₂⟩ :=
    auxiliaryNormalizedBlock_historyCopy_with_collarMembership U s B P hP root hM hW
      N hN h₃M h₃N height
  obtain ⟨Y, _, hYT, hYS, hYI, hE, hpT, hpS, hpI, hfφ, hfT, hfS, hfI⟩ :=
    auxiliaryGas_historyBlock_copy_faces U s h₃M t g B hB P hP root hM hWin N hTiles hN height
  have eT := auxiliaryStageCopy_eq_of_support N' W A D φ T
    Y.history.lower.intermediate X.history.lower.intermediate hYT hT
  have eS := auxiliaryStageCopy_eq_of_support N' W A D φ S
    Y.history.lower.finalSurface X.history.lower.finalSurface hYS hS
  have eI := auxiliaryStageCopy_eq_of_support N' W A D φ I
    Y.history.interface X.history.interface hYI hI
  rw [eT] at hpT hfT
  rw [eS] at hpS hfS
  rw [eI] at hpI hfI
  have hEnergy : X.history.excess = B.val.history.excess := by
    change (cylEnergy (matchingPeriodHom N') X.history.interface : ℝ) -
      cylEnergy (matchingPeriodHom N') (matchingSurface N') = _
    rw [← eI]
    exact hE
  exact ⟨X, hcopy, hT, hS, hI, hEnergy, hpT, hpS, hpI, hfφ, hfT, hfS, hfI, h₀, h₁, h₂⟩

end TiltedIsing.Impl.RG
