-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryRadiusCoding
import TiltedIsing.Impl.Interface.HistoryFootprintNonempty

/-! # Finite reference faces certify a physical cube in an SOS chart -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Each coordinate of a physical cube is attained by a reference face
on a transverse sorting line through the cube. -/
theorem sosPlanarReference_cubeCoordinate_faces (σ : Cube → Bool)
    (hσ : IsMonotoneSurface σ) (hends : ∀ i : Fin 3, HasFiberEnds i σ)
    (c : Cube) (i : Fin 3) :
    ∃ q ∈ orientedReferenceFaces σ, cubeCoord q.1.1 i = cubeCoord c i := by
  have h0 := axisReferenceDot_exists 0 σ hσ.1 (hends 0) (axisPlanePoint 0 c)
  have h1 := axisReferenceDot_exists 1 σ hσ.2.1 (hends 1) (axisPlanePoint 1 c)
  obtain ⟨d, hd, hdt, hdf⟩ := h0
  obtain ⟨e, he, het, hef⟩ := h1
  have hface (x : Cube) (j : Fin 3) (ht : σ x = true)
      (hf : σ (x + TiltedIsing.unitVec j) = false) :
      (((x,j),true) : OrientedReferenceFace) ∈ orientedReferenceFaces σ := by
    exact ⟨by simp [IsReferencePlaquette, ht, hf], ht⟩
  fin_cases i
  · refine ⟨_, hface e 1 het hef, ?_⟩
    change e.1 = c.1
    exact congrArg (fun z : Square => z.1) he
  · exact ⟨_, hface d 0 hdt hdf, congrArg Prod.fst hd⟩
  · exact ⟨_, hface d 0 hdt hdf, congrArg Prod.snd hd⟩

/-- Retaining the coordinate reference faces places the physical cube
itself inside the chart's injective neighborhood. -/
theorem sosPhysicalRadiusHistoryChart_cube_mem_of_coordinate_faces
    {n a b : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b}
    (C : SosPhysicalRadiusHistoryChart φ β r o) (c : Cube)
    (h : ∀ i : Fin 3, ∃ q ∈ orientedReferenceFaces φ.1,
      SosFinitePlanarHistory.faceTile q ∈ C.tiles ∧ cubeCoord q.1.1 i = cubeCoord c i) :
    c ∈ C.geometry.neighborWindow := by
  apply C.geometry.window_subset
  change c ∈ planarHistory_cubeBox (fun j => C.lower j - 1) (fun j => C.upper j + 1)
  rw [planarHistory_mem_cubeBox]
  intro i
  obtain ⟨q, hq, ht, he⟩ := h i
  obtain ⟨hl, hu⟩ := C.box q ⟨hq,ht⟩ i
  omega

end
end TiltedIsing.Impl.Transfer
end
