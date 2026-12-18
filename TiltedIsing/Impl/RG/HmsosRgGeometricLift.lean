-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgPlanarCoefficients

/-! # Geometric lifts without a containing reference

Remark 4.5 [`rem:rg-sources`]; §6.2.3 [`sec:hmsos-rooting`]. The centroid-ball construction only
uses the actual partial matching, not extendability to an HMSOS surface.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical
local instance hmsosRgGeometricLiftTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance hmsosRgGeometricLiftVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- All black-anchored edges over P with both centroids in a fixed ball. -/
def rgGeometricLift {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (center : DiagonalPoint) (r : ℝ) : Finset (HexVertex × HexVertex) :=
  ((triangleCenterBall_finite center r).prod (triangleCenterBall_finite center r)).toFinset.filter
    (fun e => honeycomb.Adj e.1 e.2 ∧ e.1.2 = true ∧ projectPeriodicTile n Θ₁ Θ₂ e ∈ P)

/-- Exact membership in the geometric lift. -/
theorem mem_rgGeometricLift {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (center : DiagonalPoint) (r : ℝ) (e : HexVertex × HexVertex) :
    e ∈ rgGeometricLift P center r ↔
      periodDistance true (triangleCenter e.1) center ≤ r ∧
      periodDistance true (triangleCenter e.2) center ≤ r ∧
      honeycomb.Adj e.1 e.2 ∧ e.1.2 = true ∧ projectPeriodicTile n Θ₁ Θ₂ e ∈ P := by
  simp only [rgGeometricLift,Finset.mem_filter,Set.Finite.mem_toFinset,
    Set.mem_prod,Set.mem_setOf_eq,and_assoc]

/-- Every physical black tile has a black-anchored planar edge representative. -/
theorem periodicBlackTile_exists_edge {n Θ₁ Θ₂ : ℕ+} (t : PeriodicTile n Θ₁ Θ₂)
    (ht : t.1.2 = true) :
    ∃ e : HexVertex × HexVertex,
      honeycomb.Adj e.1 e.2 ∧ e.1.2 = true ∧ projectPeriodicTile n Θ₁ Θ₂ e = t := by
  obtain ⟨p,hp⟩ := QuotientAddGroup.mk_surjective t.1.1
  let e := (blackVertex p,whiteVertex (honeycombNeighborCoord p t.2))
  refine ⟨e,(honeycomb_adj_black_iff _ _).mpr ⟨t.2,rfl⟩,rfl,?_⟩
  apply Prod.ext
  · exact Prod.ext hp (rfl.trans ht.symm)
  · exact edgeOrientation_blackNeighbor p t.2

/-- Period shifts preserve the projected direction-labelled edge. -/
theorem projectPeriodicTile_translate_period {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (hp : p ∈ diagonalLattice n Θ₁ Θ₂) (e : HexVertex × HexVertex)
    (he : e.1.2 = true) :
    projectPeriodicTile n Θ₁ Θ₂ (translatedEdge p e) = projectPeriodicTile n Θ₁ Θ₂ e := by
  apply Prod.ext
  · simpa only [projectPeriodicTile,translatedEdge,translateHex,he,ite_true] using
      quotientHex_translate_period hp e.1
  · exact edgeOrientation_translateSurfaceEdge p e.1 e.2

/-- Every selected tile has its representative in the common ball, including
when the pattern has no extension to any reference matching. -/
theorem rgGeometricLift_image {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hP : PeriodicBlackAnchored P)
    (center : DiagonalPoint) (D : ℝ)
    (hdiam : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D)
    (hcenter : flatTorusProjection n Θ₁ Θ₂ center ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) :
    (rgGeometricLift P center (D+1)).image (projectPeriodicTile n Θ₁ Θ₂) = P := by
  apply Finset.Subset.antisymm
  · rintro t ht
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
    exact ((mem_rgGeometricLift P center (D+1) e).mp he).2.2.2.2
  · intro t ht
    obtain ⟨e,he,hblack,hproj⟩ := periodicBlackTile_exists_edge t (hP t ht)
    have hep : projectPeriodicTile n Θ₁ Θ₂ e ∈ P := hproj ▸ ht
    have hreg := selectedTile_centroid_mem_region P e he hep e.1 (Or.inl rfl)
    obtain ⟨p,hp,hpd⟩ := flatWithin_representative n Θ₁ Θ₂ center (hdiam _ hreg _ hcenter)
    obtain ⟨v,hv,hve⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hp
    let f := translatedEdge v e
    have hfadj : honeycomb.Adj f.1 f.2 := honeycomb_translate_adj v he
    have hfc : triangleCenter f.1 = p := by
      rw [show f.1 = translateHex v e.1 from rfl,triangleCenter_translateHex]
      change realHex v = p-triangleCenter e.1 at hve
      rw [hve]
      abel
    have h₁ : periodDistance true (triangleCenter f.1) center ≤ D := by rwa [hfc]
    have h₂ : periodDistance true (triangleCenter f.2) center ≤ D+1 := by
      have hs := honeycomb_triangleCenter_step hfadj
      have ht := periodDistance_diagonal_triangle (triangleCenter f.2) (triangleCenter f.1) center
      linarith
    have hfproj : projectPeriodicTile n Θ₁ Θ₂ f = t :=
      (projectPeriodicTile_translate_period v hv e hblack).trans hproj
    refine Finset.mem_image.mpr ⟨f,(mem_rgGeometricLift P center (D+1) f).mpr
      ⟨by linarith,h₂,hfadj,hblack,by rwa [hfproj]⟩,hfproj⟩

/-- The centroid ball prevents projection from identifying two distinct edges. -/
theorem rgGeometricLift_injective {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (center : DiagonalPoint) (r : ℝ)
    (hr : 6*r < (n : ℕ)) : Set.InjOn (projectPeriodicTile n Θ₁ Θ₂)
      (rgGeometricLift P center r : Set _) := by
  intro e he f hf heq
  obtain ⟨he₁,he₂,hea,heb,hep⟩ := (mem_rgGeometricLift P center r e).mp he
  obtain ⟨hf₁,hf₂,hfa,hfb,hfp⟩ := (mem_rgGeometricLift P center r f).mp hf
  have hb : e.1 = f.1 := by
    apply quotientHex_injOn_centerBall center r hr he₁ hf₁
    simpa only [projectPeriodicTile,heb,hfb,ite_true] using congrArg Prod.fst heq
  have hi := congrArg Prod.snd heq
  change edgeOrientation e.1 e.2 = edgeOrientation f.1 f.2 at hi
  apply Prod.ext hb
  calc
    e.2 = lozengeNeighbor e.1 (edgeOrientation e.1 e.2) := (lozengeNeighbor_edgeOrientation hea).symm
    _ = lozengeNeighbor f.1 (edgeOrientation f.1 f.2) := congrArg₂ lozengeNeighbor hb hi
    _ = f.2 := lozengeNeighbor_edgeOrientation hfa

/-- Connected quotient supports give paths inside the lifted support. -/
theorem rgGeometricLift_connected {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hP : PeriodicBlackAnchored P)
    (center : DiagonalPoint) (D : ℝ) (hr : 6*(D+2) < (n : ℕ))
    (hdiam : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D)
    (hcenter : flatTorusProjection n Θ₁ Θ₂ center ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _))
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    (honeycomb.induce (triangleSupport (rgGeometricLift P center (D+1)) : Set HexVertex)).Connected := by
  have hedge : ∀ e ∈ rgGeometricLift P center (D+1), honeycomb.Adj e.1 e.2 :=
    fun e he => ((mem_rgGeometricLift P center (D+1) e).mp he).2.2.1
  apply centerBall_support_connected (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) _ center (D+1) (by linarith)
  · intro v hv
    obtain ⟨e,he,hv⟩ := (mem_triangleSupport_iff _ _).mp hv
    have hm := (mem_rgGeometricLift P center (D+1) e).mp he
    rcases hv with rfl | rfl
    · exact hm.1
    · exact hm.2.1
  · rw [← periodicPatternSupport_project n Θ₁ Θ₂ _ hedge,
      rgGeometricLift_image P hP center D hdiam hcenter]
    exact hconn

end
end TiltedIsing.Impl.RG
