-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusFullEnvelope
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstPlanarFatGeometry
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusFatGeometry
import TiltedIsing.Impl.RG.CanonicalFatProjection
import TiltedIsing.Impl.RG.HmsosRgAssemblyTorus
import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBounds

/-! # Fat geometry for the complete Step 4 torus envelope -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Topology Set MeasureTheory
  TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

private theorem point_dist_center_le_four {v : HexVertex} {x : DiagonalPoint}
    (hx : x ∈ triangleRegion v) :
    periodDistance true x (triangleCenter v) ≤ 4 := by
  have h₁ := triangleRegion_anchor_dist_le_two v hx
  have h₂ := triangleRegion_anchor_dist_le_two v (triangleCenter_mem_region v)
  change dist (diagonalEuclideanEquiv x) (diagonalEuclideanEquiv (latticePoint v.1)) ≤ 2 at h₁
  change dist (diagonalEuclideanEquiv (triangleCenter v)) (diagonalEuclideanEquiv (latticePoint v.1)) ≤ 2 at h₂
  rw [periodDistance_eq_orthonormal_dist]
  calc
    _ ≤ dist (diagonalEuclideanEquiv x) (diagonalEuclideanEquiv (latticePoint v.1)) +
        dist (diagonalEuclideanEquiv (triangleCenter v)) (diagonalEuclideanEquiv (latticePoint v.1)) :=
      dist_triangle_right (diagonalEuclideanEquiv x) (diagonalEuclideanEquiv (triangleCenter v))
        (diagonalEuclideanEquiv (latticePoint v.1))
    _ ≤ 4 := by linarith

private theorem geometricLift_region_projects {n a b : ℕ+}
    (F : Finset (HexVertex × HexVertex)) (W : Finset (PeriodicTile n a b))
    (hF : ∀ e ∈ F, honeycomb.Adj e.1 e.2)
    (hW : F.image (projectPeriodicTile n a b) = W) :
    flatTorusProjection n a b '' coveredRegion (F : Set _) =
      torusCoveredRegion n a b (periodicTilePattern n a b W : Set _) := by
  rw [← periodicCoveredSupportRegion_image]
  have read (d : DecidableEq (PeriodicTile n a b)) :
      @Finset.image _ _ d (projectPeriodicTile n a b) F = W := by
    rw [← hW]
    ext z
    simp only [Finset.mem_image]
  have htiles := periodicTilePattern_project n a b F hF
  rw [read _] at htiles
  have he : ∀ e ∈ periodicTilePattern n a b W, e ∈ (honeycombTorus n a b).edgeSet := by
    intro e h
    rw [htiles] at h
    simp only [Finset.mem_image] at h
    obtain ⟨f, hf, rfl⟩ := h
    exact (quotientHoneycomb_adj_iff _ _ _).mpr ⟨f.1, f.2, rfl, rfl, hF f hf⟩
  rw [torusCoveredRegion_eq_supportRegion _ _ _ _ he, periodicTilePattern_support]
  congr 1
  have hsupport := periodicPatternSupport_project n a b F hF
  rw [read _] at hsupport
  exact hsupport.symm

/-- The actual small geometric lift carries planar fatness to its full
periodic region, using injectivity on the closed triangles. -/
theorem interfaceRgLiftFirstGeometricLift_fat_projects
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ))
    (T : RGTorusShape) (hshape : T = hmsosRgTorusShape n a b)
    (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
    (P : RGTorusPattern T)
    (hs : IsSmallCanonicalPattern K hK (hmsosRgPattern T n a b hΛ P.val))
    (ε r : {x : ℝ // 0 < x})
    (hfat : IsFatSupportPattern ε r (interfaceRgLiftFirstGeometricLift K hK hn T hΛ P hs).val) :
    rgIsFatTorusPattern T P ε r := by
  let A := interfaceRgLiftFirstGeometricLift K hK hn T hΛ P hs
  let W := hmsosRgPattern T n a b hΛ P.val
  let D := periodicLocalityCutoff K hK * (n : ℕ)
  have hb := hmsosRgPattern_black T n a b hΛ P.val
  let c := liftFirst_exists_liftCenter W hb (hmsosRgPattern_connected T n a b hΛ P)
  let F := rgGeometricLift W c.choose (D + 1)
  have hF : hmsosRgPlanarEdges A = F := hmsosRgPatternOfEdges_edges _ _ _ _ _
  have hW : F.image (projectPeriodicTile n a b) = W := by
    change (rgGeometricLift W c.choose (D + 1)).image (projectPeriodicTile n a b) = W
    convert rgGeometricLift_image W hb c.choose D hs c.choose_spec using 1
    ext z
    simp only [Finset.mem_image]
  have read (e : HexVertex × HexVertex) (he : e ∈ F) :=
    (mem_rgGeometricLift W c.choose (D + 1) e).mp he
  have hproj := geometricLift_region_projects F W (fun e he => (read e he).2.2.1) hW
  have hmeas : MeasurableSet (coveredRegion (F : Set _)) := by
    apply IsCompact.measurableSet
    apply Finset.isCompact_biUnion
    intro e _
    exact (isCompact_triangleRegion e.1).union (isCompact_triangleRegion e.2)
  have hbound (x : DiagonalPoint) (hx : x ∈ coveredRegion (F : Set _)) :
      periodDistance true x c.choose ≤ D + 5 := by
    obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
    have h := read e he
    rcases hx with hx | hx
    · linarith [periodDistance_diagonal_triangle x (triangleCenter e.1) c.choose,
        point_dist_center_le_four hx, h.1]
    · linarith [periodDistance_diagonal_triangle x (triangleCenter e.2) c.choose,
        point_dist_center_le_four hx, h.2.1]
  have hroom : 6 * (D + 5) < (n : ℕ) := by
    have hDn := mul_le_mul_of_nonneg_right (periodicLocalityCutoff_le K hK)
      (Nat.cast_nonneg (α := ℝ) (n : ℕ))
    have hnR : (1000 : ℝ) ≤ (n : ℕ) := by exact_mod_cast hn
    dsimp only [D]
    linarith
  have hinj : Set.InjOn (flatTorusProjection n a b) (coveredRegion (F : Set _)) :=
    fun x hx y hy he => flatTorus_injectiveOn_ball n a b c.choose (D + 5) hroom
      (hbound x hx) (hbound y hy) he
  have hfat' : IsFat (coveredRegion (F : Set _)) ε r := by
    rw [← hF, hmsosRgPlanarEdges_coe]
    exact hfat.2
  apply hmsosRgFatPattern_of_shape n a b T hshape hΛ P ε r
  have hf := isFatTorus_projection_of_injective n a b _ ε r hmeas hinj hfat'
  rwa [hproj] at hf

private theorem witnessGeometryError_tendsto {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    Tendsto (interfaceRgWitnessGeometryError U) atTop (𝓝 0) := by
  have hR : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  have hi := (tendsto_inv_atTop_zero.comp hR).const_mul (70 : ℝ)
  have hd : Tendsto historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  have hLB : Tendsto (fun β => historyLength β / historyBudget β) atTop (𝓝 0) := by
    simpa only [historyLength, historyBudget, witnessLength, witnessBudget, witnessPowerScale,
      Real.sqrt_eq_rpow] using witnessScale_ratios.2.2.2.2.1
  have hLI : Tendsto (fun β => historyLength β / interfaceHistoryBudget β) atTop (𝓝 0) := by
    have h := hLB.const_mul (1 / 2 : ℝ)
    simp only [mul_zero] at h
    refine h.congr fun β => ?_
    simp only [interfaceHistoryBudget, div_eq_mul_inv, mul_inv_rev]
    ring
  unfold interfaceRgWitnessGeometryError
  simpa only [div_eq_mul_inv, mul_zero, add_zero, Function.comp_def] using
    hi.add (((hd.add hLI).const_mul (interfaceWitnessConstantOf U)).const_mul 32)

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- Every nonzero fat envelope in the complete torus reader has the doubled
-- size threshold and uniform flat-torus geometry, including the planar branch.
theorem interfaceRgTorusFullFatEnvelopeLiftFirst_geometry {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
        ∀ {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ))
          (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β)
          (T : RGTorusShape) (hshape : T = hmsosRgTorusShape n a b)
          (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b) (P : RGTorusPattern T),
          (interfaceRgTorusFullEnvelopeLiftFirst U K hK hn false β β _
            hL _ hR T hΛ P).toReal ≠ 0 →
          interfaceHistoryBudget β ≤ (rgTorusPatternSize P : ℝ) ∧
            rgIsFatTorusPattern T P ⟨ε β, hε⟩ ⟨historyRadius β / 2, hr⟩ := by
  obtain ⟨ε₀, hε₀, h₀⟩ := interfaceRgPlanarFatEnvelopeLiftFirst_geometry U
  have hε₁ := witnessGeometryError_tendsto U
  refine ⟨fun β => max (ε₀ β) (interfaceRgWitnessGeometryError U β),
    by simpa only [max_self] using hε₀.max hε₁, ?_⟩
  filter_upwards [h₀, interfaceRgTorusExtendableFatEnvelopeLiftFirst_geometry U] with β h₀ h₁
  obtain ⟨he, hr, h₀⟩ := h₀
  refine ⟨he.trans_le (le_max_left _ _), hr, ?_⟩
  intro n a b hn hL hR T hshape hΛ P hfat
  unfold interfaceRgTorusFullEnvelopeLiftFirst at hfat
  split at hfat
  · rename_i hs
    let A := interfaceRgLiftFirstGeometricLift K hK hn T hΛ P hs
    obtain ⟨hsize, hf⟩ := h₀ A (fun h => hfat (by rw [h, ENNReal.toReal_zero]))
    rw [(interfaceRgLiftFirstGeometricLift_spec K hK hn T hΛ P hs).2.1]
    exact ⟨hsize, rgIsFatTorusPattern_mono_epsilon T P _ _ _ (le_max_left _ _)
      (interfaceRgLiftFirstGeometricLift_fat_projects K hK hn T hshape hΛ P hs _ _ hf)⟩
  · obtain ⟨_, hsize, e, r, heq, hrq, hf⟩ := h₁ (by omega : 3 ≤ (n : ℕ))
      hL hR T hshape hΛ P β hfat
    have hr' : r = ⟨historyRadius β / 2, hr⟩ := Subtype.ext hrq
    rw [hr'] at hf
    exact ⟨hsize, rgIsFatTorusPattern_mono_epsilon T P _ _ _ (heq.le.trans (le_max_right _ _)) hf⟩

end
end TiltedIsing.Impl.RG
