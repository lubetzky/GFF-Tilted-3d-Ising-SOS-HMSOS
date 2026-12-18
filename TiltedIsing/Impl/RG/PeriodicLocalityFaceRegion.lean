-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPlanarLift
public import TiltedIsing.Impl.Lozenge.GeometryConnected

/-! # Whole unit faces and the closed lozenges

§2 [`sec:tetris`]; the proof of Lemma 4.10 [`lem:periodic-locality`]: the real points of a projected unit
plaquette are exactly its closed honeycomb rhombus, in the same difference
coordinates used by the geometric diameter theorem.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- The inverse diagonal chart on one face has exactly the closed rhombus
as its domain. In particular this identity includes face boundaries. -/
theorem planarFacePoint_on_face_iff (c : Cube) (i : Fin 3) (t : DiagonalPoint) :
    OnCubeFace c i (planarFacePoint c i t) ↔ t ∈ lozengeRegion (plaquetteEdge c i) := by
  fin_cases i <;>
    simp [OnCubeFace, planarFacePoint, Fin.forall_fin_succ, abs_le,
      lozengeRegion, mem_triangleRegion_iff, plaquetteEdge, blackVertex,
      whiteVertex, diagProj, cubeCoord, Prod.sub_def]
  all_goals grind

/-- Every point of the closed physical face projects into the existing
lozenge region; no second representation of the rhombus is introduced. -/
theorem OnCubeFace.diagonalCoordinates_mem {c : Cube} {i : Fin 3} {x : Fin 3 → ℝ}
    (hx : OnCubeFace c i x) : diagonalCoordinates x ∈ lozengeRegion (plaquetteEdge c i) := by
  apply (planarFacePoint_on_face_iff c i _).mp
  have he : planarFacePoint c i (diagonalCoordinates x) = x := by
    funext k
    have hi := hx.1
    fin_cases i <;> fin_cases k <;>
      simp [planarFacePoint, diagonalCoordinates, cubeCoord] at hi ⊢ <;> linarith
  rw [he]
  exact hx

/-- The full real face projects onto the entire closed rhombus. -/
theorem diagonalCoordinates_image_cubeFace (c : Cube) (i : Fin 3) :
    diagonalCoordinates '' {x | OnCubeFace c i x} = lozengeRegion (plaquetteEdge c i) := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact OnCubeFace.diagonalCoordinates_mem hx
  · intro ht
    exact ⟨planarFacePoint c i t, (planarFacePoint_on_face_iff c i t).mpr ht,
      planarFacePoint_coordinates c i t⟩

end
end TiltedIsing.Impl.RG

