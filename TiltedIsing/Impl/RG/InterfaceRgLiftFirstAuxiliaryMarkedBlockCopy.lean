-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryHistoryEnergy
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryTiles
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLabelReadout
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorTubeIntrinsic
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRows
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # The actual marked term supplies the lift-first history window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Ising
open scoped Classical

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The raw torus pattern of the actual revised gas term contains the
projection of each supported history block's complete expanded window. -/
theorem auxiliaryLiftFirstGas_historyBlock_window_subset (t : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (B : AuxiliaryLiftFirstNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support)
    (P : TorusPartialMatching Λ)
    (hW : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryLiftFirstGasPatternTiles U s t g) : Set _) ⊆ P.support) :
    auxiliaryLiftFirstTriangleWindow B.val ⊆ P.liftSupport := by
  intro v hv
  obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hv
  obtain ⟨q, hq, hvq⟩ := hC
  have hvq' := (mem_projectedPlaquetteTriangles_iff q.1 v).mpr hvq
  let r := cylOrientedFace (auxiliaryPeriodMap S₀) q
  have hrC : r ∈ auxiliaryLiftFirstExpandedFootprint B.val C := by
    rw [← Finset.mem_coe, auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset]
    exact ⟨q, hq, rfl⟩
  have hr : r ∈ auxiliaryLiftFirstExpandedFaces B.val :=
    Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, hrC⟩
  let e := U.auxiliaryPlaquetteEquiv s
  let p := e.symm (interfaceCylinderPlaquetteProjection S₀ q.1)
  have hp : p ∈ (auxiliaryLiftFirstNormalizedGasData U s t).pattern g :=
    Finset.mem_biUnion.mpr ⟨Sum.inl B, hB, Finset.mem_image_of_mem _ hr⟩
  let z : ↥(interfacePerturbedContactFaces U s (auxiliaryReference S₀)) :=
    ⟨p, auxiliaryLiftFirstNormalizedGas_pattern_subset U s t g hp⟩
  have ht : auxiliaryContactReferenceTile U s z ∈ auxiliaryLiftFirstGasPatternTiles U s t g :=
    Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr hp)
  apply hW
  rw [Finset.mem_coe, Lozenge.mem_periodicPatternSupport_iff]
  refine ⟨auxiliaryContactReferenceTile U s z, ht, ?_⟩
  obtain ⟨_, hface⟩ := orientedReferenceFace_positive_of_monotone _
    (auxiliaryReference_isMonotone S₀) q hq.1
  have hm : quotientHex Λ v ∈ periodicTileEdge (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryContactReferenceTile U s z) := by
    rw [auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ hface z
      (e.apply_symm_apply _), periodicTileEdge_project _ _ _ _ (plaquetteEdge_adj _ _)]
    simpa [projectedPlaquetteTriangles, Sym2.mem_iff] using
      (Set.mem_image_of_mem (quotientHex Λ) (show v ∈ (projectedPlaquetteTriangles q.1 : Set _) from hvq'))
  simpa [periodicTileEdge, Sym2.mem_iff] using hm

/-- The copied block of an actual revised marked term satisfies all
destination history tests and carries its owner correspondence and excess.
The presence of the block forces the destination vertical step to be active. -/
theorem auxiliaryLiftFirstGas_historyBlock_copy
    (h₃M : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (B : AuxiliaryLiftFirstNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryLiftFirstGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (N : HoneycombTorusMatching Λ)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N))
    (hTiles : auxiliaryLiftFirstGasPatternTiles U s t g ⊆ canonicalMatchingTiles N)
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let N' := N₀.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let H := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let φ := auxiliaryReference S₀
    ∃ Y : AuxiliaryInterfaceHistory N₀,
      (∀ c, MeetsW W c →
        Y.history.lower.intermediate (c - D) = T (c - A) ∧
        Y.history.lower.finalSurface (c - D) = H (c - A) ∧
        Y.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ H Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I Y.history.interface ∧
      AuxiliaryOwnerSupportMatch 0 B.val.history.lower.outerDefects Y.history.lower.outerDefects T W A D ∧
      AuxiliaryOwnerSupportMatch 1 B.val.history.lower.innerDefects Y.history.lower.innerDefects H W A D ∧
      AuxiliaryOwnerSupportMatch 2 B.val.history.verticalDefects Y.history.verticalDefects I W A D ∧
      Y.history.excess = B.val.history.excess := by
  have h₃N := auxiliaryLiftFirstGasPattern_verticalActive_of_block U s t h₃M g B hB N hTiles
  exact auxiliaryLiftFirst_historyCopy_with_owners_excess U s B.val P hP root hM
    (auxiliaryLiftFirstGas_historyBlock_window_subset U s t g B hB P hW) N hN h₃M h₃N height

end TiltedIsing.Impl.RG
