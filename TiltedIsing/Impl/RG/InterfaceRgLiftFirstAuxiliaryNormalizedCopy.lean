-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryExpandedGraph
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryMarkedBlockCopy
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage

/-! # Destination normalized blocks of the actual revised marked gas -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Tetris

private theorem rootedFaceCopy_iUnion {L α α' : Type} [AddCommGroup L]
    {G G' : L →+ Cube} {W : Set HexVertex} {t : Cube}
    (e : α ≃ α') (V : α → Set (CylOrientedFace G)) (V' : α' → Set (CylOrientedFace G'))
    (copy : ∀ d, AuxiliaryLiftFirstRootedFaceCopy G G' W t (V d) (V' (e d))) :
    AuxiliaryLiftFirstRootedFaceCopy G G' W t (⋃ d, V d) (⋃ d, V' d) := by
  choose F anchor src dst using copy
  refine ⟨⋃ d, F d, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hf
    exact anchor d f hd
  · simp only [Set.image_iUnion, src]
  · rw [← e.surjective.iUnion_comp V']
    simp only [dst, Set.image_iUnion]

/-- The finite expanded window is the union of the isolated component orbit masks. -/
theorem liftFirst_expandedFaces_coe {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S) :
    (auxiliaryLiftFirstExpandedFaces X : Set (CylOrientedFace (auxiliaryPeriodMap S))) =
      ⋃ C, cylOrientedFace (auxiliaryPeriodMap S) '' cylLiftFirstInterfaceExpandedFootprint X.history C := by
  ext f
  simp only [Finset.mem_coe, auxiliaryLiftFirstExpandedFaces, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Set.mem_iUnion, auxiliaryLiftFirstExpandedFootprint, Set.Finite.mem_toFinset]

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- Every actual marked-gas block copies to a normalized destination block
with the same excess and the same expanded footprint on the common lift
(§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirstGas_normalizedBlock_copy
    (h₃M : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (X : AuxiliaryLiftFirstNormalizedBlock S₀) (hX : Sum.inl X ∈ g.support)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryLiftFirstGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (N : HoneycombTorusMatching Λ)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N))
    (hTiles : auxiliaryLiftFirstGasPatternTiles U s t g ⊆ canonicalMatchingTiles N)
    (height : ℤ) :
    let S' := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight S'.planeMatching root.val.1
    let A : Cube := (a, a, a)
    let B : Cube := (b, b, b)
    let W := P.liftComponent root
    ∃ Y : AuxiliaryLiftFirstNormalizedBlock S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S₀)
        X.val.history.lower.intermediate Y.val.history.lower.intermediate ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S₀)
        X.val.history.lower.finalSurface Y.val.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S₀)
        X.val.history.interface Y.val.history.interface ∧
      Y.val.history.excess = X.val.history.excess ∧
      AuxiliaryLiftFirstRootedFaceCopy (auxiliaryPeriodMap S₀) (auxiliaryPeriodMap S') W (A - B)
        {f | f ∈ auxiliaryLiftFirstExpandedFaces X.val} {f | f ∈ auxiliaryLiftFirstExpandedFaces Y.val} := by
  intro S' a b A B W
  have h₃N := auxiliaryLiftFirstGasPattern_verticalActive_of_block U s t h₃M g X hX N hTiles
  have win := auxiliaryLiftFirstGas_historyBlock_window_subset U s t g X hX P hW
  obtain ⟨Y, hH, hJ, hI, Q, masks⟩ :=
    auxiliaryLiftFirst_historyCopy_expandedGraph X.val P hP root hM win N hN h₃M h₃N height
  obtain ⟨Z, _, _, _, hIZ, _, _, _, hE⟩ :=
    auxiliaryLiftFirstGas_historyBlock_copy U s h₃M t g X hX P hP root hM hW N hN hTiles height
  have hYZ : Y = Z := auxiliaryHistory_interface_injective S'
    (auxiliaryStageCopy_eq_of_support S'.planeMatching W A B (auxiliaryReference S₀)
      X.val.history.interface Y.history.interface Z.history.interface hI hIZ)
  subst Z
  have connected := (auxiliaryLiftFirst_normalized_iff_expandedConnected X.val).mp X.property
  let Y' : AuxiliaryLiftFirstNormalizedBlock S' :=
    ⟨Y, (auxiliaryLiftFirst_normalized_iff_expandedConnected Y).mpr (Q.connected_iff.mp connected)⟩
  have hroot := rootedFaceCopy_iUnion Q.toEquiv
    (fun C => cylOrientedFace (auxiliaryPeriodMap S₀) '' cylLiftFirstInterfaceExpandedFootprint X.val.history C)
    (fun C => cylOrientedFace (auxiliaryPeriodMap S') '' cylLiftFirstInterfaceExpandedFootprint Y.history C)
    masks
  obtain ⟨F, hF, src, dst⟩ := hroot
  exact ⟨Y', hH, hJ, hI, hE, F, hF, (liftFirst_expandedFaces_coe X.val).trans src, (liftFirst_expandedFaces_coe Y).trans dst⟩

end TiltedIsing.Impl.RG
