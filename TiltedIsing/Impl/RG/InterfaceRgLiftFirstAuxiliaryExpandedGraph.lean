-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryExpandedMasks
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryNormalized
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryBlocks

/-! # The expanded overlap graph of an actual copied lift-first history -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Tetris
open scoped Classical

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

private theorem expandedFootprint_not_disjoint_iff (C D : AuxiliaryLiftFirstBaseComponent X) :
    ¬ Disjoint (auxiliaryLiftFirstExpandedFootprint X C) (auxiliaryLiftFirstExpandedFootprint X D) ↔
      ((cylOrientedFace G '' cylLiftFirstInterfaceExpandedFootprint X.history C) ∩
        (cylOrientedFace G '' cylLiftFirstInterfaceExpandedFootprint X.history D)).Nonempty := by
  rw [← Finset.disjoint_coe, Set.not_disjoint_iff_nonempty_inter]
  simp only [auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset]

/-- The revised expanded overlap graph copies by the bijection which preserves
the exact expanded masks of each isolated component. -/
theorem auxiliaryLiftFirst_historyCopy_expandedGraph
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : HoneycombTorusMatching L)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (height : ℤ) :
    let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N
    let G' := auxiliaryPeriodMap S'
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight S'.planeMatching root.val.1
    let A : Cube := (a, a, a)
    let B : Cube := (b, b, b)
    let t := A - B
    let W := P.liftComponent root
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.lower.intermediate Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.lower.finalSurface Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      ∃ Q : overlapGraph (auxiliaryLiftFirstExpandedFootprint X) ≃g
          overlapGraph (auxiliaryLiftFirstExpandedFootprint Y),
        ∀ C, AuxiliaryLiftFirstRootedFaceCopy G G' W t
          (cylOrientedFace G '' cylLiftFirstInterfaceExpandedFootprint X.history C)
          (cylOrientedFace G' '' cylLiftFirstInterfaceExpandedFootprint Y.history (Q C)) := by
  intro S' G' a b A B t W
  obtain ⟨Y, hH, hJ, hI, Q, masks⟩ :=
    auxiliaryLiftFirst_historyCopy_expandedMasks X P hP root hM hW N hN h₃M h₃N height
  refine ⟨Y, hH, hJ, hI, ⟨Q, ?_⟩, masks⟩
  intro C D
  refine and_congr Q.injective.ne_iff ?_
  exact (expandedFootprint_not_disjoint_iff Y (Q C) (Q D)).trans
    ((liftFirst_rootedFaceCopy_inter_nonempty_iff P hP root S.planeMatching S'.planeMatching
      hM hN t (masks C) (masks D)).symm.trans (expandedFootprint_not_disjoint_iff X C D).symm)

/-- A history is a normalized block exactly when its revised expanded graph
is connected. In particular an isomorphism of the actual expanded graphs
transports the normalized-block condition. -/
theorem auxiliaryLiftFirst_normalized_iff_expandedConnected :
    auxiliaryLiftFirstExpandedComponents X = {Finset.univ} ↔
      (overlapGraph (auxiliaryLiftFirstExpandedFootprint X)).Connected := by
  constructor
  · intro h
    have hu : (Finset.univ : Finset (AuxiliaryLiftFirstBaseComponent X)) ∈
        auxiliaryLiftFirstExpandedComponents X := by rw [h]; exact Finset.mem_singleton_self _
    exact (overlapGraphUnivIso (auxiliaryLiftFirstExpandedFootprint X)).connected_iff.mp
      ((auxiliaryLiftFirstExpandedComponents_isOverlapPartition X).2.1 _ hu).2
  · intro h
    symm
    apply TiltedIsing.Impl.Sos.EnlargedGas.overlapPartition_unique
    refine ⟨by simp, ?_, ?_⟩
    · intro B hB
      obtain rfl := Finset.mem_singleton.mp hB
      have : Nonempty (AuxiliaryLiftFirstBaseComponent X) := h.nonempty
      exact ⟨Finset.univ_nonempty, (overlapGraphUnivIso (auxiliaryLiftFirstExpandedFootprint X)).connected_iff.mpr h⟩
    · intro B hB B' hB' hne
      exact (hne ((Finset.mem_singleton.mp hB).trans (Finset.mem_singleton.mp hB').symm)).elim

end TiltedIsing.Impl.RG
