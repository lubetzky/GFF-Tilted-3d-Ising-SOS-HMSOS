-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityCandidateOutput

/-! # Actual periodic candidates lift into the finite output

See the proof of Lemma 4.10 [`lem:periodic-locality`]. The support lift, complete footprint neighborhood,
enlargement, local activity and dot anchor use one common chart.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance candidateLiftSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance candidateLiftTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- A common column chart that retains the near representative of every
selected reference dot, as extracted from diameter in the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def AnchoredPatternChart {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (U : Finset Square) (center : DiagonalPoint) (D : ℝ) : Prop :=
  EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U ∧
    ∀ x : Square,
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.dot x)) ∈ P →
      ∃ z ∈ U, (QuotientAddGroup.mk z : TransverseTorus n Θ₁ Θ₂) =
        QuotientAddGroup.mk x ∧ periodDistance true (physicalDotCenter φ z) center ≤ D

/-- The anchored chart supplies the original pattern-column test. -/
theorem AnchoredPatternChart.columns {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    {U : Finset Square} {center : DiagonalPoint} {D : ℝ}
    (h : AnchoredPatternChart φ P U center D) (x : Square)
    (hx : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.dot x)) ∈ P) :
    QuotientAddGroup.mk x ∈ U.image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) := by
  obtain ⟨z,hz,he,_⟩ := h.2 x hx
  exact Finset.mem_image.mpr ⟨z,hz,he⟩

/-- Injectivity of the chart forces every selected dot in it to be the
near representative retained by the geometric extraction. -/
theorem AnchoredPatternChart.dot_near {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    {U : Finset Square} {center : DiagonalPoint} {D : ℝ}
    (h : AnchoredPatternChart φ P U center D) (x : Square) (hx : x ∈ U)
    (hP : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.dot x)) ∈ P) :
    periodDistance true (physicalDotCenter φ x) center ≤ D := by
  obtain ⟨z,hz,he,hn⟩ := h.2 x hP
  have hz' := h.1.injOn_support hz hx he
  simpa only [hz'] using hn

/-- A periodic support with actual enlargement in P has a unique finite
chart lift. Its entire actual planar enlargement lies in the output lift,
and its physical activity is exactly preserved. -/
theorem periodicCandidate_lift_into_output {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (U : Finset Square)
    (center : DiagonalPoint) (D : ℝ) (hchart : AnchoredPatternChart φ P U center D)
    (hperiod : 6*(D+2) < (n : ℕ))
    (hdiam : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D)
    (hcenter : flatTorusProjection n Θ₁ Θ₂ center ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _))
    (Q : Finset (TransverseTorus n Θ₁ Θ₂)) (hQ : PeriodicSupportConnected Q)
    (hQP : periodicEnlargedFootprint φ Q (historyBudget β) (historyLength β)
      (historyRadius β) hR ⊆ P) :
    ∃ S : Finset Square, S ⊆ U ∧
      S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) = Q ∧
      footprintStackNeighborhood S ⊆ U ∧ IsPlanarDefectSupport S ∧
      enlargedPattern (periodicSortingPlanarReference φ) β hR S ⊆
        sortingOutputLift φ P center D ∧
      periodicHmsosDefectActivity φ β Q =
        hmsosDefectActivity (periodicSortingPlanarReference φ) β S := by
  classical
  have hfoot := (periodicFootprintPattern_subset_enlarged φ Q
    (historyBudget β) (historyLength β) (historyRadius β) hR).trans hQP
  obtain ⟨S,hSU,hi,hNU,hN⟩ := periodicCandidate_footprintChart_of_patternColumns
    φ P U hchart.1 hchart.columns Q hfoot
  have hS : IsPlanarDefectSupport S :=
    (periodicSupportConnected_image_iff S (hchart.1.mono hSU)).mp (hi.symm ▸ hQ)
  have he : periodicEnlargedFootprint φ Q (historyBudget β) (historyLength β)
      (historyRadius β) hR =
      (enlargedPattern (periodicSortingPlanarReference φ) β hR S).image
        (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) := by
    rw [← hi]
    exact periodicEnlargedFootprint_eq_rotated_image φ S hN _ _ _ hR
  obtain ⟨x,hx⟩ := hS.1
  have hdot := planarFootprintDot_mem φ.sortSpin S
    (footprintStack_support_mem_neighborhood S hx)
  have hdotP : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.dot x)) ∈ P := by
    rw [← sortingRotate_planarFootprintDot φ x]
    rw [he] at hQP
    apply hQP
    exact Finset.mem_image.mpr ⟨_,footprintStackPattern_subset_enlargedPatternAtScales
      (periodicSortingPlanarReference φ) _ _ _ hR S hdot,rfl⟩
  refine ⟨S,hSU,hi,hNU,hS,?_,?_⟩
  · apply enlargedPattern_subset_outputLift_of_dotAnchor φ β hR S hS P center D
      hperiod (he ▸ hQP) hdiam hcenter x hx
    exact hchart.dot_near x (hSU hx) hdotP
  · rw [← hi]
    exact periodicHmsosDefectActivity_eq_planar_of_embeddedChart β φ S (hchart.1.mono hSU)

end
end TiltedIsing.Impl.RG

