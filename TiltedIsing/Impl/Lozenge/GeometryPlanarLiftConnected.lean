-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPlanarLift

/-!
# The common diagonal displacement on a connected pattern

Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]: propagate the displacement across adjacent triangles
of a connected pattern in two monotone reference tilings.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

theorem planarFacePoint_on_triangleSide (c : Cube) (i j : Fin 3) (v : HexVertex)
    (hv : v = (plaquetteEdge c i).1 ∨ v = (plaquetteEdge c i).2) :
    OnCubeFace c i (planarFacePoint c i (triangleSideMidpoint v j)) := by
  rcases hv with rfl | rfl
  · exact planarFacePoint_on_side c i j true
  · exact planarFacePoint_on_side c i j false

/-- Actual faces above two adjacent triangles meet above their common
side midpoint. No choice of reference lift changes this fact. -/
theorem surfaceFaces_sidePoint_eq (φ : PlanarFootprintReference)
    (e f : φ.tiling) (v : HexVertex) (j : Fin 3)
    (hv : v = e.val.1 ∨ v = e.val.2)
    (hw : lozengeNeighbor v j = f.val.1 ∨ lozengeNeighbor v j = f.val.2) :
    planarFacePoint (φ.face e).val.1 (φ.face e).val.2 (triangleSideMidpoint v j) =
      planarFacePoint (φ.face f).val.1 (φ.face f).val.2 (triangleSideMidpoint v j) := by
  apply steppedSurface_point_eq_of_coordinates φ.monotone
  · refine ⟨_, _, (φ.face e).property, ?_⟩
    apply planarFacePoint_on_triangleSide
    rwa [φ.face_edge]
  · refine ⟨_, _, (φ.face f).property, ?_⟩
    rw [← triangleSideMidpoint_neighbor v j]
    apply planarFacePoint_on_triangleSide
    rwa [φ.face_edge]
  · rw [planarFacePoint_coordinates, planarFacePoint_coordinates]

/-- The vertical displacement between lifts of one tile. Since Υ
has kernel ℤ(1,1,1), this specifies the full displacement. -/
def commonTileDisplacement (φ ψ : PlanarFootprintReference)
    (e : φ.tiling) (he : e.val ∈ ψ.tiling) : ℤ :=
  (ψ.face ⟨e.val, he⟩).val.1.2.2 - (φ.face e).val.1.2.2

theorem commonTileDisplacement_adj (φ ψ : PlanarFootprintReference)
    (e f : φ.tiling) (he : e.val ∈ ψ.tiling) (hf : f.val ∈ ψ.tiling)
    (v : HexVertex) (j : Fin 3)
    (hv : v = e.val.1 ∨ v = e.val.2)
    (hw : lozengeNeighbor v j = f.val.1 ∨ lozengeNeighbor v j = f.val.2) :
    commonTileDisplacement φ ψ e he = commonTileDisplacement φ ψ f hf := by
  let t := triangleSideMidpoint v j
  have hφ := congrFun (surfaceFaces_sidePoint_eq φ e f v j hv hw) 2
  have hψ := congrFun (surfaceFaces_sidePoint_eq ψ ⟨e.val, he⟩ ⟨f.val, hf⟩ v j hv hw) 2
  have heqE : plaquetteEdge (φ.face e).val.1 (φ.face e).val.2 =
      plaquetteEdge (ψ.face ⟨e.val, he⟩).val.1 (ψ.face ⟨e.val, he⟩).val.2 := by
    rw [φ.face_edge, ψ.face_edge]
  have heqF : plaquetteEdge (φ.face f).val.1 (φ.face f).val.2 =
      plaquetteEdge (ψ.face ⟨f.val, hf⟩).val.1 (ψ.face ⟨f.val, hf⟩).val.2 := by
    rw [φ.face_edge, ψ.face_edge]
  have hE := planarFacePoint_kernel _ _ _ _ heqE t 2
  have hF := planarFacePoint_kernel _ _ _ _ heqF t 2
  have hr : (commonTileDisplacement φ ψ e he : ℝ) =
      (commonTileDisplacement φ ψ f hf : ℝ) := by
    unfold commonTileDisplacement
    dsimp [t] at hE hF
    linarith
  exact_mod_cast hr

/-- Pick the tile of P containing a given support triangle. This uses
only the finite pattern, with no ambient reference in the definition. -/
def patternTileAt (P : Finset (HexVertex × HexVertex))
    (v : ↥(triangleSupport P)) : {e // e ∈ P} :=
  ⟨Classical.choose ((mem_triangleSupport_iff P v.val).mp v.property),
    (Classical.choose_spec ((mem_triangleSupport_iff P v.val).mp v.property)).1⟩

theorem patternTileAt_incident (P : Finset (HexVertex × HexVertex))
    (v : ↥(triangleSupport P)) :
    v.val = (patternTileAt P v).val.1 ∨ v.val = (patternTileAt P v).val.2 :=
  (Classical.choose_spec ((mem_triangleSupport_iff P v.val).mp v.property)).2

/-- Every lift of a finite connected pattern in two monotone tilings
has one common integral diagonal displacement (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
theorem commonPattern_faceLift (φ ψ : PlanarFootprintReference)
    (P : Finset (HexVertex × HexVertex))
    (hφ : (P : Set _) ⊆ φ.tiling) (hψ : (P : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected) :
    ∃ k : ℤ, ∀ e : {e // e ∈ P},
      (ψ.face ⟨e.val, hψ e.property⟩).val.1 =
        (φ.face ⟨e.val, hφ e.property⟩).val.1 + (k, k, k) := by
  let δ (v : ↥(triangleSupport P)) : ℤ :=
    commonTileDisplacement φ ψ ⟨(patternTileAt P v).val, hφ (patternTileAt P v).property⟩
      (hψ (patternTileAt P v).property)
  have hstep {v w : ↥(triangleSupport P)}
      (ha : (honeycomb.induce (triangleSupport P : Set HexVertex)).Adj v w) : δ v = δ w := by
    have hneighbor : ∃ j, w.val = lozengeNeighbor v.val j := by
      cases hb : v.val.2
      · obtain ⟨j, hj⟩ := (honeycomb_adj_white_iff v.val.1 w.val).mp
          (by
            have hv : whiteVertex v.val.1 = v.val := Prod.ext rfl hb.symm
            rw [hv]
            exact ha)
        exact ⟨j, by simpa [lozengeNeighbor, hb] using hj⟩
      · obtain ⟨j, hj⟩ := (honeycomb_adj_black_iff v.val.1 w.val).mp
          (by
            have hv : blackVertex v.val.1 = v.val := Prod.ext rfl hb.symm
            rw [hv]
            exact ha)
        exact ⟨j, by simpa [lozengeNeighbor, hb] using hj⟩
    obtain ⟨j, hj⟩ := hneighbor
    exact commonTileDisplacement_adj φ ψ _ _ _ _ v.val j
      (patternTileAt_incident P v) (hj ▸ patternTileAt_incident P w)
  obtain ⟨root⟩ := hconn.nonempty
  refine ⟨δ root, ?_⟩
  have hconst (v : ↥(triangleSupport P)) : δ root = δ v := by
    obtain ⟨p⟩ := hconn.preconnected root v
    induction p with
    | nil => rfl
    | cons hvw p ih => exact (hstep hvw).trans ih
  intro e
  have hv : e.val.1 ∈ triangleSupport P :=
    (mem_triangleSupport_iff P e.val.1).mpr ⟨e.val, e.property, Or.inl rfl⟩
  let v : ↥(triangleSupport P) := ⟨e.val.1, hv⟩
  have htile : (patternTileAt P v).val = e.val := by
    obtain ⟨a, ha, huniq⟩ := φ.isPerfectMatching.2 e.val.1
    exact (huniq _ ⟨hφ (patternTileAt P v).property, patternTileAt_incident P v⟩).trans
      (huniq _ ⟨hφ e.property, Or.inl rfl⟩).symm
  have hk : commonTileDisplacement φ ψ ⟨e.val, hφ e.property⟩ (hψ e.property) = δ root := by
    have hc := (hconst v).symm
    dsimp [δ] at hc
    simpa only [htile] using hc
  have hedge : plaquetteEdge (φ.face ⟨e.val, hφ e.property⟩).val.1
      (φ.face ⟨e.val, hφ e.property⟩).val.2 =
      plaquetteEdge (ψ.face ⟨e.val, hψ e.property⟩).val.1
        (ψ.face ⟨e.val, hψ e.property⟩).val.2 := by
    rw [φ.face_edge, ψ.face_edge]
  have hkernel := (plaquetteEdge_eq_kernel _ _ _ _ hedge).2
  simpa only [← hk, commonTileDisplacement] using hkernel

end
end TiltedIsing.Impl.Lozenge
