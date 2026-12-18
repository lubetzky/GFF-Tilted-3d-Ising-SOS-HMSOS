-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityOutputConnected

/-! # A common support chart with actual dot anchors

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Each chosen support representative is anchored by its
actual reference dot in the small diagonal ball. This prevents choosing
different period sheets for different enlargements.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance anchoredChartSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance anchoredChartTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Projected midpoint of the sorting-direction reference face, the proof of Lemma 4.10 [`lem:periodic-locality`]. It has the actual reference height at the specified column. -/
def physicalDotCenter {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (x : Square) : DiagonalPoint :=
  ((φ.height x : ℝ)-1/2-x.2,(x.1 : ℝ)-x.2)

/-- The black-triangle centroid is within one unit of its reference-dot
midpoint in the actual diagonal Euclidean metric. -/
theorem physicalDot_triangleCenter_near {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (x : Square) :
    periodDistance true (triangleCenter (surfacePlaquetteEdge φ.spin (φ.dot x)).1)
      (physicalDotCenter φ x) ≤ 1 := by
  have he : triangularDistanceSq
      (triangleCenter (surfacePlaquetteEdge φ.spin (φ.dot x)).1)
      (physicalDotCenter φ x) = 1/18 := by
    simp [triangularDistanceSq,triangleCenter,surfacePlaquetteEdge,
      PeriodicFootprintReference.dot,plaquetteEdge,blackVertex,latticePoint,
      diagProj,physicalDotCenter]
    ring
  change Real.sqrt (triangularDistanceSq _ _) ≤ 1
  rw [he]
  exact Real.sqrt_le_one.mpr (by norm_num)

/-- The small-pattern chart retains the actual near-dot representative
of every selected quotient dot, with no lower bound on the periods. -/
theorem periodicLocality_anchoredSupportChart
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/1000 ∧ ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ)/(n : ℕ), ((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K →
      ∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      P.Nonempty →
      (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin →
      HasFlatDiameter n Θ₁ Θ₂
        (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) (η*(n : ℕ)) →
      ∀ center : DiagonalPoint,
        flatTorusProjection n Θ₁ Θ₂ center ∈
          torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _) →
      ∃ U : Finset Square,
        EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U ∧
        ∀ x : Square,
          projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.dot x)) ∈ P →
          ∃ z ∈ U, (QuotientAddGroup.mk z : TransverseTorus n Θ₁ Θ₂) =
            QuotientAddGroup.mk x ∧
            periodDistance true (physicalDotCenter φ z) center ≤ η*(n : ℕ) := by
  classical
  obtain ⟨c,hc,hshort⟩ := periodicHmsos_shortest K hK
  let η := min (1/1000 : ℝ) (c/3600)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  refine ⟨η,hη,min_le_left _ _,?_⟩
  intro n Θ₁ Θ₂ hs φ P hne hP hdiam center hcenter
  let D := η*(n : ℕ)
  let A := physicalPatternLift φ P center D
  have hd := physicalPatternLift_transverse_diameter φ P center D
  have hf := surfaceLiftTransverseSites_finite A (90*D) hd
  let U := hf.toFinset
  have hU : (U : Set Square) = surfaceLiftTransverseSites A := hf.coe_toFinset
  have hwidth : 1 ≤ 90*D := by
    obtain ⟨t,ht⟩ := hne
    obtain ⟨e,⟨q,rfl⟩,he⟩ := hP ht
    have hq : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) ∈ P := he.symm ▸ ht
    have hw := physicalPattern_diameter_lower φ P q hq D hdiam
    linarith
  have hchart : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U := by
    apply embeddedSupportChart_of_liftDiameter U D hwidth
    · apply surfaceLiftTransverseSites_diameter A (90*D) hd
      rw [hU]
    · intro v hv hnv
      have h := (hshort n Θ₁ Θ₂ hs v hnv).1 hv
      have he : η ≤ c/3600 := min_le_right _ _
      have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
      dsimp [D]
      nlinarith
  refine ⟨U,hchart,?_⟩
  intro x hx
  let r : Fin 3 → ℝ := fun i => if i = 0 then (φ.height x : ℝ)-1/2
    else if i = 1 then (x.1 : ℝ) else (x.2 : ℝ)
  have hr : OnCubeFace (φ.dot x).val.1 (φ.dot x).val.2 r := by
    constructor
    · norm_num [r,PeriodicFootprintReference.dot,cubeCoord]
      ring
    · intro i hi
      fin_cases i
      · exact False.elim (hi rfl)
      · norm_num [r,PeriodicFootprintReference.dot,cubeCoord]
      · norm_num [r,PeriodicFootprintReference.dot,cubeCoord]
  have hsurface : OnSteppedSurface φ.spin r := ⟨_,_,(φ.dot x).property,hr⟩
  have hregion := physicalFace_point_mem_covered φ P (φ.dot x) hx r hr
  obtain ⟨p,hp,hpd⟩ := flatWithin_representative n Θ₁ Θ₂ center (hdiam _ hregion _ hcenter)
  obtain ⟨a,ha⟩ := physicalSteppedSurface_lift_representative φ r p hp
  let γ := physicalPeriods n Θ₁ Θ₂ a
  let y := r+realCubeVector γ
  have hy : y ∈ A := by
    refine ⟨physicalSteppedSurface_translate φ γ ⟨a,rfl⟩ hsurface,?_,?_⟩
    · change flatTorusProjection n Θ₁ Θ₂ (diagonalCoordinates y) ∈ _
      rw [ha,hp]
      exact hregion
    · change periodDistance true (diagonalCoordinates y) center ≤ D
      rwa [ha]
  let z := x+transversePeriods n Θ₁ Θ₂ a
  have hzU : z ∈ U := by
    rw [← Finset.mem_coe,hU]
    refine ⟨y,hy,?_,?_⟩
    · simp [y,r,z,realCubeVector,cubeCoord,γ,transversePeriods_apply,physicalPeriods]
    · simp [y,r,z,realCubeVector,cubeCoord,γ,transversePeriods_apply,physicalPeriods]
  refine ⟨z,hzU,?_,?_⟩
  · apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨a,?_⟩
    change transversePeriods n Θ₁ Θ₂ a = x+transversePeriods n Θ₁ Θ₂ a-x
    abel
  · have hh := φ.height_period x γ ⟨a,rfl⟩
    have hc : physicalDotCenter φ z = diagonalCoordinates y := by
      have hz : z = x + transverseProjection γ := rfl
      rw [physicalDotCenter,hz,hh]
      ext <;> simp [y,r,diagonalCoordinates,realCubeVector,cubeCoord,transverseProjection] <;> ring
    rw [hc,ha]
    exact hpd

end
end TiltedIsing.Impl.RG

