-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgLiftCarrier

/-! # Small partial matchings have genuine planar RG lifts

Remark 4.5 [`rem:rg-sources`]; §6.2.3 [`sec:hmsos-rooting`]. Extendability is not needed for
geometric lifting; it is tested only when evaluating the planar coefficient.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical
local instance hmsosRgSmallLiftTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance hmsosRgSmallLiftVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- A generic planar lift in the fixed physical sorting coordinates. -/
structure HmsosRgSmallLift {n Θ₁ Θ₂ : ℕ+} (P : Finset (PeriodicTile n Θ₁ Θ₂)) where
  pattern : RGPlanarPattern
  black : ∀ e ∈ hmsosRgPlanarEdges pattern, e.1.2 = true
  projects : (hmsosRgPlanarEdges pattern).image
    (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) = P
  injective : Set.InjOn (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e))
    (hmsosRgPlanarEdges pattern : Set _)

/-- A centroid-ball lift gives a generic lift of every connected partial matching. -/
theorem hmsosRgSmallLift_exists {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hP : PeriodicBlackAnchored P)
    (hm : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ P))
    (hc : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
    (center : DiagonalPoint) (D : ℝ) (hr : 6*(D+2) < (n : ℕ))
    (hd : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D)
    (hcenter : flatTorusProjection n Θ₁ Θ₂ center ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) :
    Nonempty (HmsosRgSmallLift P) := by
  let F := rgGeometricLift P center (D+1)
  have ha : ∀ e ∈ F, honeycomb.Adj e.1 e.2 := fun e he =>
    ((mem_rgGeometricLift P center (D+1) e).mp he).2.2.1
  have hmatch := rgGeometricLift_matching P hm center (D+1) (by linarith : 6*(D+1) < (n : ℕ))
  have hconn := rgGeometricLift_connected P hP center D hr hd hcenter hc
  have hb : ∀ e ∈ F, e.1.2 = true := fun e he =>
    ((mem_rgGeometricLift P center (D+1) e).mp he).2.2.2.1
  let Q := hmsosRgPatternOfEdges F ha hmatch hconn hb
  let S := hmsosRgInverseRotate Q
  have hSF : hmsosRgPlanarEdges S = F.image (fun e => sortingRotateEdge (sortingRotateEdge e)) := by
    rw [hmsosRgInverseRotate_edges,hmsosRgPatternOfEdges_edges]
  have hrot (e : HexVertex × HexVertex) :
      sortingRotateEdge (sortingRotateEdge (sortingRotateEdge e)) = e :=
    Prod.ext (sortingRotateHex_cube e.1) (sortingRotateHex_cube e.2)
  refine ⟨⟨S,?_,?_,?_⟩⟩
  · intro e he
    rw [hSF] at he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact ((mem_rgGeometricLift P center (D+1) f).mp hf).2.2.2.1
  · rw [hSF,Finset.image_image]
    simpa only [Function.comp_def,hrot] using rgGeometricLift_image P hP center D hd hcenter
  · intro e he f hf heq
    rw [hSF] at he hf
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hf
    simp only [hrot] at heq
    have hab := rgGeometricLift_injective P center (D+1) (by linarith) ha hb heq
    exact congrArg (fun e => sortingRotateEdge (sortingRotateEdge e)) hab

/-- A geometric lift extends precisely when it gives a canonical planar extension. -/
def HmsosRgSmallLift.extension {n Θ₁ Θ₂ : ℕ+} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (L : HmsosRgSmallLift P) (φ : PlanarFootprintReference)
    (hφ : L.pattern.1.1 ⊆ φ.tiling) : CanonicalPlanarExtension P where
  pattern := hmsosRgPlanarEdges L.pattern
  reference := φ
  in_reference := by simpa only [hmsosRgPlanarEdges_coe] using hφ
  connected := hmsosRgPlanarEdges_connected L.pattern
  projects := L.projects
  injective := L.injective

/-- Any canonical extension already defines a valid generic planar lift. -/
def CanonicalPlanarExtension.rgSmallLift {n Θ₁ Θ₂ : ℕ+} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (E : CanonicalPlanarExtension P) : HmsosRgSmallLift P := by
  have ha : ∀ e ∈ E.pattern, honeycomb.Adj e.1 e.2 :=
    fun e he => E.reference.isPerfectMatching.1 e (E.in_reference he)
  have hm : ∀ e ∈ E.pattern, ∀ f ∈ E.pattern,
      e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 → e = f := by
    intro e he f hf hs
    have huniq (v : HexVertex) (hve : v = e.1 ∨ v = e.2) (hvf : v = f.1 ∨ v = f.2) : e = f := by
      obtain ⟨g,hg,hgu⟩ := E.reference.isPerfectMatching.2 v
      exact (hgu e ⟨E.in_reference he,hve⟩).trans (hgu f ⟨E.in_reference hf,hvf⟩).symm
    rcases hs with h | h | h | h
    · exact huniq e.1 (Or.inl rfl) (Or.inl h)
    · exact huniq e.1 (Or.inl rfl) (Or.inr h)
    · exact huniq e.2 (Or.inr rfl) (Or.inl h)
    · exact huniq e.2 (Or.inr rfl) (Or.inr h)
  let Q := hmsosRgPatternOfEdges E.pattern ha hm E.connected
    (fun _ he => planarReference_edge_black E.reference (E.in_reference he))
  refine ⟨Q,?_,?_,?_⟩
  · intro e he
    rw [hmsosRgPatternOfEdges_edges] at he
    exact planarReference_edge_black E.reference (E.in_reference he)
  · simpa only [Q,hmsosRgPatternOfEdges_edges] using E.projects
  · simpa only [Q,hmsosRgPatternOfEdges_edges] using E.injective

/-- The planar generic coefficient of the lift supplied by an extension
is exactly its reference-independent planar coefficient triple. -/
theorem CanonicalPlanarExtension.rgSmallLift_parts {n Θ₁ Θ₂ : ℕ+}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} (E : CanonicalPlanarExtension P)
    (β : ℝ) (hR : 2 ≤ historyRadius β) :
    hmsosRgPlanarParts β hR E.rgSmallLift.pattern = E.coefficients β hR := by
  have hφ : E.rgSmallLift.pattern.1.1 ⊆ E.reference.tiling := E.in_reference
  rw [hmsosRgPlanarParts_eq β hR E.rgSmallLift.pattern E.reference hφ]
  simp only [CanonicalPlanarExtension.rgSmallLift,hmsosRgPatternOfEdges_edges]
  rfl

end
end TiltedIsing.Impl.RG
