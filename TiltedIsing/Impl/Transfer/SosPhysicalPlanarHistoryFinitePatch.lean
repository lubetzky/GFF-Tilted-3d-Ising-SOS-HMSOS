-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryRadiusCoding
import TiltedIsing.Impl.RG.PeriodicLocalityOutputChart
import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetRoot
import TiltedIsing.Impl.Lozenge.TorusBall

/-! # The exact SOS radius chart is a finite tiling query

The SOS cutoff is defined using entire triangles. Inside an embedding
margin, the complete triangle test is exactly its covering-plane test,
including the open-ball boundary.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

local instance radiusPatchVertexFinite (n a b : ℕ+) :
    Fintype (QuotientHexVertex (diagonalLattice n a b)) := Fintype.ofFinite _
local instance radiusPatchTileFinite (n a b : ℕ+) :
    Fintype (PeriodicTile n a b) := Fintype.ofFinite _

private theorem flatTorusBall_projection_iff {n a b : ℕ+} {c x : DiagonalPoint}
    {ρ R : ℝ} (hR : 6 * R < (n : ℝ)) (hρ : ρ ≤ R)
    (hx : periodDistance true x c ≤ R) :
    flatTorusProjection n a b x ∈ flatTorusBall n a b (flatTorusProjection n a b c) ρ ↔
      periodDistance true x c < ρ := by
  constructor
  · rintro ⟨u,v,hu,hv,huv⟩
    let s := (periodDistance true u v + ρ) / 2
    have hs : periodDistance true u v ≤ s := by dsimp [s]; linarith
    have hsρ : s < ρ := by dsimp [s]; linarith
    obtain ⟨y,hy,hyc⟩ := flatWithin_representative n a b c ⟨u,v,hu,hv,hs⟩
    have he := flatTorus_injectiveOn_ball n a b c R hR
      (show periodDistance true y c ≤ R from hyc.trans (hsρ.le.trans hρ)) hx hy
    exact he ▸ hyc.trans_lt hsρ
  · exact fun h => ⟨x,c,rfl,rfl,h⟩

private theorem triangleRegion_distance_le {c : DiagonalPoint} {v : HexVertex} {ρ : ℝ}
    (hv : periodDistance true (triangleCenter v) c ≤ ρ+1)
    {x : DiagonalPoint} (hx : x ∈ triangleRegion v) :
    periodDistance true x c ≤ ρ+5 := by
  rw [periodDistance_eq_orthonormal_dist] at hv ⊢
  simp only [diagonalEuclideanEquiv_apply] at hv ⊢
  have hi := triangleRegion_anchor_dist_le_two v hx
  have hj := triangleRegion_anchor_dist_le_two v (triangleCenter_mem_region v)
  have ht := dist_triangle (diagonalEuclidean x) (diagonalEuclidean (latticePoint v.1))
    (diagonalEuclidean (triangleCenter v))
  have h := dist_triangle (diagonalEuclidean x) (diagonalEuclidean (triangleCenter v))
    (diagonalEuclidean c)
  rw [dist_comm (diagonalEuclidean (latticePoint v.1))] at ht
  linarith

private theorem radiusTriangle_iff {n a b : ℕ+} {c : DiagonalPoint} {ρ : ℝ}
    (hN : 6 * (ρ+5) < (n : ℝ)) {v : HexVertex}
    (hv : periodDistance true (triangleCenter v) c ≤ ρ+1) :
    quotientHex (diagonalLattice n a b) v ∈ sosTriangleBall n a b (flatTorusProjection n a b c) ρ ↔
      ∀ x ∈ triangleRegion v, periodDistance true x c < ρ := by
  unfold sosTriangleBall
  rw [Finset.mem_filter, quotientTriangleRegion_projection]
  constructor
  · intro h x hx
    have hq := h.2 (Set.mem_image_of_mem _ hx)
    exact (flatTorusBall_projection_iff hN (by linarith)
      (triangleRegion_distance_le hv hx)).mp hq
  · intro h
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,c,rfl,rfl,h x hx⟩

section Endpoints
local instance radiusPatchVertexEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance radiusPatchTileEq (n a b : ℕ+) :
    DecidableEq (PeriodicTile n a b) := Classical.decEq _

private theorem tileEndpoints_iff {n a b : ℕ+} {e : HexVertex × HexVertex}
    (hadj : honeycomb.Adj e.1 e.2) :
    let t := projectPeriodicTile n a b e
    let u := quotientHex (diagonalLattice n a b)
    ∀ (S : Finset (QuotientHexVertex (diagonalLattice n a b))),
      t.1 ∈ S ∧ quotientNeighbor (diagonalLattice n a b) t.1 t.2 ∈ S ↔
        u e.1 ∈ S ∧ u e.2 ∈ S := by
  dsimp only
  intro S
  have h := periodicPatternSupport_project n a b {e}
    (by intro t ht; simpa only [Finset.mem_singleton.mp ht] using hadj)
  have hproj : ({e} : Finset (HexVertex × HexVertex)).image (projectPeriodicTile n a b) =
      {projectPeriodicTile n a b e} := Finset.image_singleton _ _
  rw [hproj] at h
  have hleft : ∀ t : PeriodicTile n a b,
      periodicPatternSupport n a b {t} =
        {t.1, quotientNeighbor (diagonalLattice n a b) t.1 t.2} := by
    intro t
    simp only [periodicPatternSupport, Finset.singleton_biUnion]
    exact Finset.ext fun x => by simp only [Finset.mem_insert, Finset.mem_singleton]
  have hright : triangleSupport ({e} : Finset (HexVertex × HexVertex)) = {e.1,e.2} := by
    simp only [triangleSupport, Finset.singleton_biUnion]
  rw [hleft, hright, Finset.image_insert, Finset.image_singleton] at h
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    iff_of_eq (congrArg (fun Q : Finset (QuotientHexVertex (diagonalLattice n a b)) => Q ⊆ S) h)

end Endpoints

/-- The finite reference-agnostic list of tiles whose two whole triangles
fit in the planar cutoff. This list is independent of the torus. -/
def sosPlanarRadiusTiles (center : DiagonalPoint) (ρ : ℝ) :
    Finset (HexVertex × HexVertex) :=
  ((triangleCenterBall_finite center ρ).prod (triangleCenterBall_finite center ρ)).toFinset.filter
    fun e => (∀ x ∈ triangleRegion e.1, periodDistance true x center < ρ) ∧
      (∀ x ∈ triangleRegion e.2, periodDistance true x center < ρ)

/-- Membership requires that both closed triangles fit in the radius cutoff. -/
theorem mem_sosPlanarRadiusTiles {center : DiagonalPoint} {ρ : ℝ}
    {e : HexVertex × HexVertex} :
    e ∈ sosPlanarRadiusTiles center ρ ↔
      (∀ x ∈ triangleRegion e.1, periodDistance true x center < ρ) ∧
      (∀ x ∈ triangleRegion e.2, periodDistance true x center < ρ) := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨?_,h⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨(h.1 _ (triangleCenter_mem_region _)).le, (h.2 _ (triangleCenter_mem_region _)).le⟩

/-- Any chart over the exact periodic radius cutoff reads precisely the
planar radius patch of the reference. In particular, its normalized
kernel is fixed by a finite tiling cylinder, across all large periods. -/
theorem SosPhysicalRadiusHistoryChart.tiles_eq_planarFilter
    {n a b : ℕ+} {β ρ : ℝ} {center : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.val)
    (C : SosPhysicalRadiusHistoryChart φ β ρ center) :
    C.tiles = (sosPlanarRadiusTiles center ρ).filter (fun e => e ∈ surfacePlaquetteImage φ.val) := by
  have hR : 0 ≤ historyRadius β := by unfold historyRadius; positivity
  have hN : 6 * (ρ+5) < (n : ℝ) := by linarith [C.large]
  ext e
  rw [Finset.mem_filter, mem_sosPlanarRadiusTiles]
  constructor
  · intro he
    have href := C.inReference he
    have hb := C.bounded e he
    have ht : projectPeriodicTile n a b e ∈ C.tiles.image (projectPeriodicTile n a b) :=
      Finset.mem_image.mpr ⟨e,he,rfl⟩
    rw [C.projects] at ht
    have ht' := (Finset.mem_filter.mp ht).2.2
    have hedges := (planarHistory_reference φ hφ).isPerfectMatching.1 e href
    have hts := (tileEndpoints_iff (n := n) (a := a) (b := b) hedges _).mp ht'
    exact ⟨⟨(radiusTriangle_iff hN hb.1).mp hts.1,
      (radiusTriangle_iff hN hb.2).mp hts.2⟩, href⟩
  · rintro ⟨⟨hu,hv⟩,href⟩
    have h₁ := (hu _ (triangleCenter_mem_region e.1)).le
    have h₂ := (hv _ (triangleCenter_mem_region e.2)).le
    have hedges := (planarHistory_reference φ hφ).isPerfectMatching.1 e href
    have ht : projectPeriodicTile n a b e ∈
        sosReferenceRadiusTiles φ (flatTorusProjection n a b center) ρ := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ⟨e,href,rfl⟩, ?_⟩
      exact (tileEndpoints_iff (n := n) (a := a) (b := b) hedges _).mpr
        ⟨(radiusTriangle_iff hN (h₁.trans (by linarith))).mpr hu,
          (radiusTriangle_iff hN (h₂.trans (by linarith))).mpr hv⟩
    rw [← C.projects] at ht
    obtain ⟨e', he', heq⟩ := Finset.mem_image.mp ht
    let Ω := insert e C.tiles
    have hΩ : (Ω : Set _) ⊆ (planarHistory_reference φ hφ).tiling := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact href
      · exact C.inReference hd
    have hb : ∀ d ∈ Ω, periodDistance true (triangleCenter d.1) center ≤ ρ+1 ∧
        periodDistance true (triangleCenter d.2) center ≤ ρ+1 := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact ⟨h₁.trans (by linarith), h₂.trans (by linarith)⟩
      · exact C.bounded d hd
    have hi := sosKernelPatternProjection_injective (n := n) (Θ₁ := a) (Θ₂ := b)
      (planarHistory_reference φ hφ) Ω hΩ center (ρ+1) C.tileMargin hb
    exact (hi (Finset.mem_insert_of_mem he') (Finset.mem_insert_self _ _) heq) ▸ he'

/-- Equality of finite tiling coordinates identifies the chart of the
exact radius cutoff across different periods. -/
theorem sosPhysicalRadiusHistoryCharts_eq_of_finitePatch
    {n₁ a₁ b₁ n₂ a₂ b₂ : ℕ+} {β ρ : ℝ} {center : DiagonalPoint}
    {φ₁ : PeriodicTorusSurface n₁ a₁ b₁} {φ₂ : PeriodicTorusSurface n₂ a₂ b₂}
    (hφ₁ : IsMonotoneSurface φ₁.val) (hφ₂ : IsMonotoneSurface φ₂.val)
    (C₁ : SosPhysicalRadiusHistoryChart φ₁ β ρ center)
    (C₂ : SosPhysicalRadiusHistoryChart φ₂ β ρ center)
    (h : ∀ e ∈ sosPlanarRadiusTiles center ρ,
      e ∈ surfacePlaquetteImage φ₁.val ↔ e ∈ surfacePlaquetteImage φ₂.val) :
    C₁.tiles = C₂.tiles := by
  rw [C₁.tiles_eq_planarFilter hφ₁, C₂.tiles_eq_planarFilter hφ₂]
  ext e
  simp only [Finset.mem_filter]
  exact and_congr_right (fun he => h e he)

end
end TiltedIsing.Impl.Transfer
end
