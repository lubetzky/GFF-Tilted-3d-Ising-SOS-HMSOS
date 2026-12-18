-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterAllocatedSiteMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumOriginalOrder
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSourceRoot

/-! # Source pins of the full shell-zero field histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer

/-- The original allocated BBF factor vanishes outside the source incidence
carrier, including a free endpoint that receives no source. -/
theorem physicalT3_outerAllocatedBBFFactor_incident
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (w : Fin m → E)
    (h : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k n)
    (owner : Fin m → Fin k)
    (hne : physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C w h owner ≠ 0) :
    VacuumTorusAllocationIncident w owner h.1 := by
  by_contra hmissing
  have hz := physicalVacuumAllocatedAmplitudes_eq_zero_of_not_incident D β ξ hT cut y w owner h.1 hmissing
  dsimp only at hz
  apply hne
  simp only [physicalT3OuterAllocatedBBFFactor, outerBBFProduct, hz, mul_zero, zero_mul]

/-- A nonzero allocated field history has both sites of each labelled
source on its owning input. In particular a specified source can pin
the BBF tree before any outgoing position is summed. -/
theorem physicalT3_outerAllocatedBBFFactor_sourceSupport
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (w : Fin m → E)
    (h : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k n)
    (owner : Fin m → Fin k)
    (hne : physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C w h owner ≠ 0)
    (j : Fin m) :
    rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (w j).val)) ⊆
      torusFirstTreesInputSupport (h.1 (owner j)) :=
  torusFirstTrees_edgeSupport_subset_inputSupport
    ((physicalT3_outerAllocatedBBFFactor_incident D β ξ hT cut y C w h owner hne).1 j)

end TiltedIsing.Impl.RG.Packet3
