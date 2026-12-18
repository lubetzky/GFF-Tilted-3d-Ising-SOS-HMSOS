-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryRestriction
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPlaquetteSupport
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Geometry recorded by the revised auxiliary history window

The lifted triangle window records the reference faces and all three spin
differences in the revised expanded footprints, as required in the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Ising

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "φ" => auxiliaryReference S

/-- Triangle support of all revised expanded footprints on the common lift. -/
def auxiliaryLiftFirstTriangleWindow : Set HexVertex :=
  ⋃ B : AuxiliaryLiftFirstBaseComponent X,
    projectedFootprintTriangleSupport (cylLiftFirstInterfaceExpandedFootprint X.history B)

private theorem oldFace_in_expanded (B : AuxiliaryLiftFirstBaseComponent X)
    (q : OrientedReferenceFace) (hq : q ∈ (cylLiftFirstInterfaceBaseFootprintComponents H F B).1)
    (hφ : q ∈ orientedReferenceFaces φ) :
    q ∈ cylLiftFirstInterfaceExpandedFootprint X.history B := by
  let v := (plaquetteEdge q.1.1 q.1.2).1
  have hv : v ∈ projectedPlaquetteTriangles q.1 :=
    (mem_projectedPlaquetteTriangles_iff q.1 v).mpr (Or.inl rfl)
  exact ⟨hφ, v, hv, Or.inl (Or.inl (Or.inl ⟨q, hq, (mem_projectedPlaquetteTriangles_iff _ _).mp hv⟩))⟩

/-- All projected triangles of an assigned lifted reference face belong to the revised window. -/
theorem auxiliaryLiftFirst_assignedFace_in_window
    (d : CylLiftFirstInterfaceBaseObject H F) (q : OrientedReferenceFace)
    (hq : q ∈ cylLiftFirstInterfaceBaseAssignedFootprint H F d)
    (hφ : q ∈ orientedReferenceFaces φ) :
    (↑(projectedPlaquetteTriangles q.1) : Set HexVertex) ⊆ auxiliaryLiftFirstTriangleWindow X := by
  let B := (cylLiftFirstInterfaceBaseOverlapGraph H F).connectedComponentMk d
  have hB : q ∈ (cylLiftFirstInterfaceBaseFootprintComponents H F B).1 :=
    Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩
  exact fun v hv => Set.mem_iUnion.mpr ⟨B, q, oldFace_in_expanded X B q hB hφ,
    (mem_projectedPlaquetteTriangles_iff _ _).mp hv⟩

/-- The lower assignment reaches the revised window through its actual lower overlap component. -/
theorem auxiliaryLiftFirst_lowerAssignedFace_in_window
    (d : CylHistoryDefect H) (q : OrientedReferenceFace)
    (hq : q ∈ cylLiftFirstHistoryAssignedFootprint H d)
    (hφ : q ∈ orientedReferenceFaces φ) :
    (↑(projectedPlaquetteTriangles q.1) : Set HexVertex) ⊆ auxiliaryLiftFirstTriangleWindow X :=
  auxiliaryLiftFirst_assignedFace_in_window X (cylLiftFirstInterfaceLowerBaseObject H F d) q
    (Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩) hφ

/-- Every triangle of a cube changed at a recorded stage belongs to the revised window. -/
theorem auxiliaryLiftFirst_stageChange_in_window (σ : Cube → Bool)
    (hσ : σ = (H).intermediate ∨ σ = (H).finalSurface ∨ σ = X.history.interface)
    (c : Cube) (hc : σ c ≠ φ c) :
    (↑(cubeProjectionTriangles c) : Set HexVertex) ⊆ auxiliaryLiftFirstTriangleWindow X := by
  intro v hv
  obtain ⟨q, hq, hvq⟩ := auxiliaryReference_covers_triangle S v
  obtain ⟨B, hB⟩ := auxiliaryLiftFirstHistory_stageChange_mem_expandedFootprint X σ hσ c hc hq hvq hv
  exact Set.mem_iUnion.mpr ⟨B, q, hB, (mem_projectedPlaquetteTriangles_iff _ _).mp hvq⟩

end TiltedIsing.Impl.Interface
