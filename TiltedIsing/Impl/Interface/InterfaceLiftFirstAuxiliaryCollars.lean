-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryProjection
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement

/-! # Selected sorting faces in the revised auxiliary window

The middle graph can fold in diagonal projection. Its selected faces are
covered as physical faces of that graph before projection (§3.2 [`sec:sos`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "φ" => auxiliaryReference S
local notation "G" => auxiliaryPeriodMap S

/-- A stage face absent from the original reference touches a cube changed at that stage. -/
theorem auxiliaryLiftFirst_newStageFace_in_window (σ : Cube → Bool)
    (hσ : σ = (H).intermediate ∨ σ = (H).finalSurface ∨ σ = X.history.interface)
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces σ \ orientedReferenceFaces φ) :
    (↑(projectedPlaquetteTriangles q.1) : Set HexVertex) ⊆ auxiliaryLiftFirstTriangleWindow X := by
  have he : σ q.1.1 ≠ φ q.1.1 ∨
      σ (q.1.1 + TiltedIsing.unitVec q.1.2) ≠ φ (q.1.1 + TiltedIsing.unitVec q.1.2) := by
    by_contra! hs
    exact hq.2 ((orientedReferenceFaces_mem_congr σ φ q hs.1 hs.2).mp hq.1)
  intro v hv
  rcases he with he | he
  · apply auxiliaryLiftFirst_stageChange_in_window X σ hσ _ he
    exact Finset.mem_biUnion.mpr ⟨(q.1.2, true), Finset.mem_univ _,
      by simpa [cubeBoundaryBond] using hv⟩
  · apply auxiliaryLiftFirst_stageChange_in_window X σ hσ _ he
    exact Finset.mem_biUnion.mpr ⟨(q.1.2, false), Finset.mem_univ _,
      by simpa [cubeBoundaryBond] using hv⟩

/-- All selected outer reference faces project into the revised window. -/
theorem auxiliaryLiftFirst_outerFace_in_window
    (a : CylHistoryOuterDefect H) (q : OrientedReferenceFace)
    (hq : q ∈ cylLiftFirstHistoryOuterFootprint H a) :
    (↑(projectedPlaquetteTriangles q.1) : Set HexVertex) ⊆ auxiliaryLiftFirstTriangleWindow X := by
  obtain ⟨_, _, hf⟩ := Set.mem_iUnion₂.mp hq
  exact auxiliaryLiftFirst_lowerAssignedFace_in_window X (.inl a) q hq hf.1

/-- All selected inner faces, including actual intermediate dots just created
by the outer step, project into the revised window. -/
theorem auxiliaryLiftFirst_innerFace_in_window
    (g : CylHistoryInnerDefect H) (q : OrientedReferenceFace)
    (hq : q ∈ cylLiftFirstHistoryInnerFootprint H g) :
    (↑(projectedPlaquetteTriangles q.1) : Set HexVertex) ⊆ auxiliaryLiftFirstTriangleWindow X := by
  obtain ⟨_, _, hf⟩ := Set.mem_iUnion₂.mp hq
  by_cases hqφ : q ∈ orientedReferenceFaces φ
  · exact auxiliaryLiftFirst_lowerAssignedFace_in_window X (.inr g) q
      (Set.mem_iUnion₂.mpr ⟨q, hq, Or.inl ⟨rfl, hf.1, hqφ⟩⟩) hqφ
  · exact auxiliaryLiftFirst_newStageFace_in_window X _ (Or.inl rfl) q ⟨hf.1, hqφ⟩

/-- A selected third-stage face on the actual lower output is covered: a
common face uses exactly the same lifted mask on the matching reference. -/
theorem auxiliaryLiftFirst_thirdFace_in_window
    (d : ↥F) (q : OrientedReferenceFace) (hq : q ∈ cylLiftFirstThirdReferenceFootprint X.history d) :
    (↑(projectedPlaquetteTriangles q.1) : Set HexVertex) ⊆ auxiliaryLiftFirstTriangleWindow X := by
  obtain ⟨a, ha, hf⟩ := Set.mem_iUnion₂.mp hq
  by_cases hqφ : q ∈ orientedReferenceFaces φ
  · exact auxiliaryLiftFirst_assignedFace_in_window X (.inr d) q
      (Set.mem_iUnion₂.mpr ⟨a, ha, hqφ, hf.2.1, hf.2.2⟩) hqφ
  · exact auxiliaryLiftFirst_newStageFace_in_window X _ (Or.inr (Or.inl rfl)) q ⟨hf.1, hqφ⟩

end TiltedIsing.Impl.Interface
