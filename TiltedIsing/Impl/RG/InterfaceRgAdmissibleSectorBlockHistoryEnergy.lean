-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockHistoryCopy
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockBondCopy
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorActivity

/-! # Energy of the actual copied marked-gas histories -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- An actual history block of the marked auxiliary gas copies into a
containing matching with all three stages and its Ising excess preserved.
The bond-count comparison uses the same change set as the copied history
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlock_copy_excess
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
    ∃ X : AuxiliaryInterfaceHistory N₀,
      (∀ c, MeetsW W c →
        X.history.lower.intermediate (c - D) = T (c - A) ∧
        X.history.lower.finalSurface (c - D) = S (c - A) ∧
        X.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I X.history.interface ∧
      X.history.excess = B.val.history.excess := by
  intro N₀ N' a b A D W T S I φ
  have hW := auxiliaryGas_historyBlock_window_subset U s t g B hB P hWin
  have h₃N : AuxiliarySectorVerticalActive N₀ :=
    auxiliaryGasPattern_verticalActive_of_block U s t h₃M g B hB N hTiles
  obtain ⟨X, hcopy, hT, hS, hI⟩ :=
    auxiliaryNormalizedBlock_historyCopy U s B P hP root hM hW N hN h₃M h₃N height
  obtain ⟨J, _, _, hJ, hE⟩ := auxiliaryNormalizedBlock_interfaceCopy_excess_with_support
    U s B h₃M P hP root hM hW N' hN height
  have hEq := auxiliaryStageCopy_eq_of_support N' W A D φ I X.history.interface J hI hJ
  refine ⟨X, hcopy, hT, hS, hI, ?_⟩
  change (cylEnergy (matchingPeriodHom N') X.history.interface : ℝ) -
    cylEnergy (matchingPeriodHom N') (matchingSurface N') = _
  rwa [hEq]

end TiltedIsing.Impl.RG
