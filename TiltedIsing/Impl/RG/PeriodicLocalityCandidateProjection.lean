-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityCandidateLift

/-! # Planar candidates in the output chart use the same support chart

See the proof of Lemma 4.10 [`lem:periodic-locality`]. The reverse direction uses actual matching uniqueness,
so no independently selected period representative enters the family map.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance candidateProjectionSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance candidateProjectionTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The opposite triangle centroid is also within one of the dot midpoint. -/
theorem physicalDot_whiteCenter_near {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (x : Square) :
    periodDistance true (triangleCenter (surfacePlaquetteEdge φ.spin (φ.dot x)).2)
      (physicalDotCenter φ x) ≤ 1 := by
  have he : triangularDistanceSq
      (triangleCenter (surfacePlaquetteEdge φ.spin (φ.dot x)).2)
      (physicalDotCenter φ x) = 1/18 := by
    simp [triangularDistanceSq,triangleCenter,surfacePlaquetteEdge,
      PeriodicFootprintReference.dot,plaquetteEdge,whiteVertex,latticePoint,
      diagProj,physicalDotCenter]
    ring
  change Real.sqrt (triangularDistanceSq _ _) ≤ 1
  rw [he]
  exact Real.sqrt_le_one.mpr (by norm_num)

/-- Reference dots in the same quotient column give the same actual
periodic tile, with the prescribed physical height offset. -/
theorem physicalDot_project_eq_of_class {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (x z : Square)
    (he : (QuotientAddGroup.mk z : TransverseTorus n Θ₁ Θ₂) = QuotientAddGroup.mk x) :
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.dot z)) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.dot x)) := by
  obtain ⟨a,ha⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
  let γ := physicalPeriods n Θ₁ Θ₂ a
  have hz : z = x+transverseProjection γ := by
    change transversePeriods n Θ₁ Θ₂ a = z-x at ha
    change z = x+transversePeriods n Θ₁ Θ₂ a
    rw [ha]
    abel
  have hh := φ.height_period x γ ⟨a,rfl⟩
  apply (φ.projectFace_eq_iff (φ.dot z) (φ.dot x)).mpr
  refine ⟨γ,⟨a,rfl⟩,?_,rfl⟩
  rw [hz]
  simp only [PeriodicFootprintReference.dot,hh]
  ext <;> simp [transverseProjection] <;> ring

/-- Different covering columns have different actual reference dot tiles. -/
theorem physicalDot_edge_injective {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    Function.Injective (fun x => surfacePlaquetteEdge φ.spin (φ.dot x)) := by
  intro x z he
  have hh := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).1 he
  have hx := congrArg (fun q : SurfacePlaquette φ.spin => q.val.1.2.1) hh
  have hz := congrArg (fun q : SurfacePlaquette φ.spin => q.val.1.2.2) hh
  exact Prod.ext hx hz

/-- A selected dot already in the finite output lift lies at its unique
common-chart column. -/
theorem AnchoredPatternChart.column_mem_of_output_dot {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    {U : Finset Square} {center : DiagonalPoint} {D : ℝ}
    (hchart : AnchoredPatternChart φ P U center D)
    (hperiod : 6*(D+1) < (n : ℕ)) (x : Square)
    (hx : surfacePlaquetteEdge φ.spin (φ.dot x) ∈ physicalOutputLift φ P center (D+1)) :
    x ∈ U := by
  have hP := ((mem_physicalOutputLift φ P center (D+1) _).mp hx).2.2.2
  obtain ⟨z,hz,he,hn⟩ := hchart.2 x hP
  have hp := physicalDot_project_eq_of_class φ x z he
  have hzout : surfacePlaquetteEdge φ.spin (φ.dot z) ∈ physicalOutputLift φ P center (D+1) := by
    apply (mem_physicalOutputLift φ P center (D+1) _).mpr
    refine ⟨?_,?_,⟨φ.dot z,rfl⟩,hp ▸ hP⟩
    · have ht := periodDistance_diagonal_triangle
        (triangleCenter (surfacePlaquetteEdge φ.spin (φ.dot z)).1) (physicalDotCenter φ z) center
      linarith [physicalDot_triangleCenter_near φ z]
    · have ht := periodDistance_diagonal_triangle
        (triangleCenter (surfacePlaquetteEdge φ.spin (φ.dot z)).2) (physicalDotCenter φ z) center
      linarith [physicalDot_whiteCenter_near φ z]
  have heq := physicalOutputLift_projection_injective φ P center (D+1) hperiod hzout hx hp
  have hzx := physicalDot_edge_injective φ heq
  exact hzx ▸ hz

/-- Every planar candidate contributing to the finite lifted pattern is
in the same support chart used for periodic candidates. -/
theorem planarCandidate_support_subset_chart {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (U : Finset Square)
    (center : DiagonalPoint) (D : ℝ) (hchart : AnchoredPatternChart φ P U center D)
    (hperiod : 6*(D+1) < (n : ℕ)) (S : Finset Square)
    (hS : enlargedPattern (periodicSortingPlanarReference φ) β hR S ⊆
      sortingOutputLift φ P center D) : S ⊆ U := by
  intro x hx
  apply hchart.column_mem_of_output_dot hperiod x
  rw [← sortingRotate_planarFootprintDot φ x]
  apply (mem_sortingOutputLift φ P center D _).mp
  apply hS
  apply footprintStackPattern_subset_enlargedPatternAtScales
    (periodicSortingPlanarReference φ) _ _ _ hR S
  exact planarFootprintDot_mem φ.sortSpin S (footprintStack_support_mem_neighborhood S hx)

/-- Every planar candidate contributing to the finite lifted pattern is
in the same support chart used for periodic candidates. -/
theorem planarCandidate_neighborhood_subset_chart {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (U : Finset Square)
    (center : DiagonalPoint) (D : ℝ) (hchart : AnchoredPatternChart φ P U center D)
    (hperiod : 6*(D+1) < (n : ℕ)) (S : Finset Square)
    (hS : enlargedPattern (periodicSortingPlanarReference φ) β hR S ⊆
      sortingOutputLift φ P center D) : footprintStackNeighborhood S ⊆ U := by
  intro x hx
  apply hchart.column_mem_of_output_dot hperiod x
  rw [← sortingRotate_planarFootprintDot φ x]
  apply (mem_sortingOutputLift φ P center D _).mp
  apply hS
  apply footprintStackPattern_subset_enlargedPatternAtScales
    (periodicSortingPlanarReference φ) _ _ _ hR S
  exact planarFootprintDot_mem φ.sortSpin S hx

end
end TiltedIsing.Impl.RG

