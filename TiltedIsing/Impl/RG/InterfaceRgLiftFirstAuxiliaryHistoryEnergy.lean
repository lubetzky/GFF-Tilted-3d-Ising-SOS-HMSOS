-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryOwnerCopy
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryBondCopy
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage

/-! # Energy and owner agreement of the same lift-first history copy -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
  (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))
local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The excess and the three actual stage owners agree for the same
copied history. The periodized changed cubes identify the copy used
in the bond-count calculation with the admissible destination history. -/
theorem auxiliaryLiftFirst_historyCopy_with_owners_excess
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : HoneycombTorusMatching Λ)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N))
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
    let H := X.history.lower.finalSurface
    let I := X.history.interface
    let φ := auxiliaryReference S₀
    ∃ Y : AuxiliaryInterfaceHistory N₀,
      (∀ c, MeetsW W c →
        Y.history.lower.intermediate (c - D) = T (c - A) ∧
        Y.history.lower.finalSurface (c - D) = H (c - A) ∧
        Y.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ H Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I Y.history.interface ∧
      AuxiliaryOwnerSupportMatch 0 X.history.lower.outerDefects Y.history.lower.outerDefects T W A D ∧
      AuxiliaryOwnerSupportMatch 1 X.history.lower.innerDefects Y.history.lower.innerDefects H W A D ∧
      AuxiliaryOwnerSupportMatch 2 X.history.verticalDefects Y.history.verticalDefects I W A D ∧
      Y.history.excess = X.history.excess := by
  intro N₀ N' a b A D W T H I φ
  obtain ⟨Y, hcopy, hT, hH, hI, h₀, h₁, h₂⟩ :=
    auxiliaryLiftFirst_historyCopy_with_owners X P hP root hM hW N hN h₃M h₃N height
  obtain ⟨J, _, _, hJ, hE⟩ :=
    auxiliaryLiftFirst_interfaceCopy_excess U s X h₃M P hP root hM hW N' hN height
  have he := auxiliaryStageCopy_eq_of_support N' W A D φ I Y.history.interface J hI hJ
  refine ⟨Y, hcopy, hT, hH, hI, h₀, h₁, h₂, ?_⟩
  change (cylEnergy (matchingPeriodHom N') Y.history.interface : ℝ) -
    cylEnergy (matchingPeriodHom N') (matchingSurface N') = X.history.excess
  rwa [he]

end TiltedIsing.Impl.RG
