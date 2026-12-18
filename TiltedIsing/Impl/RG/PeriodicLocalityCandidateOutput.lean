-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalitySortingOutput

/-! # Candidate enlargements lie in the finite output lift

See the proof of Lemma 4.10 [`lem:periodic-locality`]: start at an actual reference dot and follow paths inside
the enlarged pattern. Small projected diameter excludes a period jump.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance candidateOutputTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The physical coordinate rotation preserves the actual diagonal metric. -/
theorem periodDistance_sortingRotation (p q : DiagonalPoint) :
    periodDistance true (sortingPlaneRotation p) (sortingPlaneRotation q) =
      periodDistance true p q := by
  change Real.sqrt (triangularDistanceSq _ _) = Real.sqrt (triangularDistanceSq _ _)
  rw [triangularDistanceSq_sortingRotation]

/-- The planar sorting dot is precisely the given reference's physical dot. -/
theorem sortingRotate_planarFootprintDot {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (x : Square) :
    sortingRotateEdge (planarFootprintDot φ.sortSpin x) =
      surfacePlaquetteEdge φ.spin (φ.dot x) := by
  unfold planarFootprintDot footprintStackDot
  rw [← plaquetteEdge_sortingRotate,columnHeight_sortSpin_eq_height]
  rfl

/-- A connected candidate anchored at a selected near dot stays in the
single finite lift of P, including every tile of each retained tube. -/
theorem enlargedPattern_subset_outputLift_of_dotAnchor {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (S : Finset Square) (hS : IsPlanarDefectSupport S)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (center : DiagonalPoint) (D : ℝ)
    (hperiod : 6*(D+2) < (n : ℕ))
    (himage : (enlargedPattern (periodicSortingPlanarReference φ) β hR S).image
      (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) ⊆ P)
    (hdiam : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D)
    (hcenter : flatTorusProjection n Θ₁ Θ₂ center ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _))
    (x : Square) (hx : x ∈ S)
    (hanchor : periodDistance true (physicalDotCenter φ x) center ≤ D) :
    enlargedPattern (periodicSortingPlanarReference φ) β hR S ⊆
      sortingOutputLift φ P center D := by
  classical
  let T := enlargedPattern (periodicSortingPlanarReference φ) β hR S
  let W := torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
  let a := fun v => sortingPlaneRotation (triangleCenter v)
  let root := (planarFootprintDot φ.sortSpin x).1
  have htiling : ∀ e ∈ T, sortingRotateEdge e ∈ surfacePlaquetteImage φ.spin := by
    intro e he
    apply (sortingRotateEdge_mem_surface φ e).mp
    exact enlargedPatternAtScales_subset_tiling (periodicSortingPlanarReference φ)
      _ _ _ hR S he
  have hW : ∀ v ∈ triangleSupport T, flatTorusProjection n Θ₁ Θ₂ (a v) ∈ W := by
    intro v hv
    obtain ⟨e,he,hv⟩ := (mem_triangleSupport_iff T v).mp hv
    have hφ := htiling e he
    have hadj := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2.1 _ hφ
    have hp := himage (Finset.mem_image.mpr ⟨e,he,rfl⟩)
    have hve : sortingRotateHex v = (sortingRotateEdge e).1 ∨
        sortingRotateHex v = (sortingRotateEdge e).2 := by
      rcases hv with rfl | rfl <;> simp [sortingRotateEdge]
    have hh := selectedTile_centroid_mem_region P _ hadj hp _ hve
    rwa [triangleCenter_sortingRotateHex] at hh
  have hdot : planarFootprintDot φ.sortSpin x ∈ T := by
    apply footprintStackPattern_subset_enlargedPatternAtScales
      (periodicSortingPlanarReference φ) _ _ _ hR S
    exact planarFootprintDot_mem φ.sortSpin S (footprintStack_support_mem_neighborhood S hx)
  have hroot : root ∈ triangleSupport T :=
    (mem_triangleSupport_iff T root).mpr ⟨_,hdot,Or.inl rfl⟩
  have hnear : periodDistance true (a root) center ≤ D+1 := by
    have he : a root = triangleCenter (surfacePlaquetteEdge φ.spin (φ.dot x)).1 := by
      rw [← sortingRotate_planarFootprintDot φ x]
      exact (triangleCenter_sortingRotateHex _).symm
    rw [he]
    have ht := periodDistance_diagonal_triangle
      (triangleCenter (surfacePlaquetteEdge φ.spin (φ.dot x)).1) (physicalDotCenter φ x) center
    linarith [physicalDot_triangleCenter_near φ x]
  have hc := connectedLift_confined honeycomb (triangleSupport T : Set HexVertex) a
    W center D hperiod (enlargedPattern_connected _ β hR S hS) hW hdiam hcenter
    (fun u _ v _ huv => by
      rw [periodDistance_sortingRotation]
      exact honeycomb_triangleCenter_step huv) root hroot hnear
  intro e he
  apply (mem_sortingOutputLift φ P center D e).mpr
  apply (mem_physicalOutputLift φ P center (D+1) _).mpr
  refine ⟨?_,?_,htiling e he,himage (Finset.mem_image.mpr ⟨e,he,rfl⟩)⟩
  · rw [show (sortingRotateEdge e).1 = sortingRotateHex e.1 from rfl,
      triangleCenter_sortingRotateHex]
    exact hc e.1 ((mem_triangleSupport_iff T e.1).mpr ⟨e,he,Or.inl rfl⟩)
  · rw [show (sortingRotateEdge e).2 = sortingRotateHex e.2 from rfl,
      triangleCenter_sortingRotateHex]
    exact hc e.2 ((mem_triangleSupport_iff T e.2).mpr ⟨e,he,Or.inr rfl⟩)

end
end TiltedIsing.Impl.RG

