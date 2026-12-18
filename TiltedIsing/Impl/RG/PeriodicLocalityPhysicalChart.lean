-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityCandidateChart
public import TiltedIsing.Impl.RG.PeriodicLocalityFaceRegion
public import TiltedIsing.Impl.RG.PeriodicLocalityChartWidth

/-! # The diameter chart on the actual physical reference

See the proof of Lemma 4.10 [`lem:periodic-locality`]. The chart is extracted directly from the given physical
surface, so its columns require no comparison with the normalized surface
of a matching. Only reference dots are needed to recover candidate columns.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance physicalChartSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance physicalChartTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Real points of the given physical reference over the pattern in the
chosen diagonal ball, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def physicalPatternLift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (center : DiagonalPoint) (D : ℝ) : Set (Fin 3 → ℝ) :=
  {x | OnSteppedSurface φ.spin x ∧
    surfaceTorusProjection n Θ₁ Θ₂ x ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _) ∧
    periodDistance true (diagonalCoordinates x) center ≤ D}

/-- Every real point on a selected physical face is in the source's
closed lozenge-covered region. -/
theorem physicalFace_point_mem_covered {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (q : SurfacePlaquette φ.spin)
    (hq : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) ∈ P)
    (x : Fin 3 → ℝ) (hx : OnCubeFace q.val.1 q.val.2 x) :
    surfaceTorusProjection n Θ₁ Θ₂ x ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _) := by
  classical
  letI : DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
    geometryPeriodicTilesQuotientDecidableEq
  let e := surfacePlaquetteEdge φ.spin q
  have hadj : honeycomb.Adj e.1 e.2 := plaquetteEdge_adj q.val.1 q.val.2
  refine ⟨e.1,e.2,hadj,?_,diagonalCoordinates x,OnCubeFace.diagonalCoordinates_mem hx,rfl⟩
  apply Finset.mem_image.mpr
  exact ⟨projectPeriodicTile n Θ₁ Θ₂ e,hq,periodicTileEdge_project n Θ₁ Θ₂ e hadj⟩

/-- Real surface points translate by the actual physical periods. -/
theorem physicalSteppedSurface_translate {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (γ : Cube)
    (hγ : γ ∈ physicalLattice n Θ₁ Θ₂) {x : Fin 3 → ℝ}
    (hx : OnSteppedSurface φ.spin x) :
    OnSteppedSurface φ.spin (x+realCubeVector γ) := by
  obtain ⟨c,i,hc,hx⟩ := hx
  refine ⟨c+γ,i,?_,?_⟩
  · constructor
    · simpa only [φ.periodic _ _ hγ] using hc.1
    · rw [add_right_comm c γ (TiltedIsing.unitVec i),φ.periodic _ _ hγ]
      exact hc.2
  · constructor
    · have hi := hx.1
      fin_cases i <;> simp [OnCubeFace,realCubeVector,cubeCoord] at hi ⊢ <;> linarith
    · intro k hk
      have hi := hx.2 k hk
      have he : cubeCoord (c+γ) k = cubeCoord c k + cubeCoord γ k := by fin_cases k <;> rfl
      rw [he,Int.cast_add]
      simpa [realCubeVector,add_sub_add_right_eq_sub] using hi

/-- Any covering representative of an actual physical surface point is
obtained by an actual physical period, rather than a newly chosen lift. -/
theorem physicalSteppedSurface_lift_representative {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (x : Fin 3 → ℝ) (p : DiagonalPoint)
    (hp : flatTorusProjection n Θ₁ Θ₂ p = surfaceTorusProjection n Θ₁ Θ₂ x) :
    ∃ a : HexCoord,
      diagonalCoordinates (x+realCubeVector (physicalPeriods n Θ₁ Θ₂ a)) = p := by
  obtain ⟨t,⟨a,ha⟩,he⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hp
  refine ⟨a,?_⟩
  rw [diagonalCoordinates_realCube_add]
  change realHex t = p-diagonalCoordinates x at he
  change diagonalPeriods n Θ₁ Θ₂ a = t at ha
  change diagonalCoordinates x + realHex (diagonalPeriods n Θ₁ Θ₂ a) = p
  rw [ha,he]
  abel

/-- Whole-face diameter bounds give a fixed width without any large-n
premise, on the actual reference as well as on a normalized one. -/
theorem physicalPattern_diameter_lower {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (q : SurfacePlaquette φ.spin)
    (hq : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) ∈ P) (D : ℝ)
    (hD : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D) :
    1/40 ≤ D := by
  obtain ⟨x,y,hx,hy,hlo,hhi⟩ := cubeFace_exists_shortPair q.val.1 q.val.2
  exact flatWithin_shortPair_lower _ _ D hlo hhi
    (hD _ (physicalFace_point_mem_covered φ P q hq y hy)
      _ (physicalFace_point_mem_covered φ P q hq x hx))

/-- The whole physical lift has the same absolute transverse diameter
bound used by the normalized matching lift. -/
theorem physicalPatternLift_transverse_diameter {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (center : DiagonalPoint) (D : ℝ) :
    ∀ x ∈ physicalPatternLift φ P center D, ∀ y ∈ physicalPatternLift φ P center D,
      |x 1-y 1|+|x 2-y 2| ≤ 90*D := by
  intro x hx y hy
  have hc := coordinateLength_le_of_periodDistance_le hx.2.2 hy.2.2
  have hd := (periodDistance_comparison true (diagonalCoordinates x) (diagonalCoordinates y)).2
  have h := steppedSurface_lipschitz φ.monotone hx.1 hy.1
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  change |x 0-y 0|+(|x 1-y 1|+|x 2-y 2|) ≤ _ at h
  linarith [abs_nonneg (x 0-y 0)]

/-- Uniform extraction of the actual physical reference's candidate
column chart from the source diameter condition. The constant precedes
all periods and references and there is no lower bound on n.
The final clause recovers every selected reference dot in this chart. -/
theorem periodicLocality_physicalSupportChart
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ η : ℝ, 0 < η ∧ ∀ n Θ₁ Θ₂ : ℕ+,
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
          QuotientAddGroup.mk x ∈ U.image
            (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) := by
  classical
  obtain ⟨c,hc,hshort⟩ := periodicHmsos_shortest K hK
  let η := min (1/100 : ℝ) (c/3600)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  refine ⟨η,hη,?_⟩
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
  refine Finset.mem_image.mpr ⟨z,hzU,?_⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨a,?_⟩
  change transversePeriods n Θ₁ Θ₂ a = x+transversePeriods n Θ₁ Θ₂ a-x
  abel

end
end TiltedIsing.Impl.RG

