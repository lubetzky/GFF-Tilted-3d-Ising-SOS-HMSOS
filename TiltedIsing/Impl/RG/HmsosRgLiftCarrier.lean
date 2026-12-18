-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgGeometricLift

/-! # The geometric lift is a generic planar partial matching

Remark 4.5 [`rem:rg-sources`]; §6.2.3 [`sec:hmsos-rooting`]. This construction does not assume a
containing planar or torus HMSOS reference.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical
local instance hmsosRgLiftCarrierTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance hmsosRgLiftCarrierVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- A finite connected black-first edge matching gives a planar RG pattern. -/
def hmsosRgPatternOfEdges (F : Finset (HexVertex × HexVertex))
    (ha : ∀ e ∈ F, honeycomb.Adj e.1 e.2)
    (hm : ∀ e ∈ F, ∀ f ∈ F,
      e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 → e = f)
    (hc : (honeycomb.induce (triangleSupport F : Set HexVertex)).Connected)
    (hb : ∀ e ∈ F, e.1.2 = true) : RGPlanarPattern := by
  let P : LozengePattern := ⟨(F : Set _),ha,hm⟩
  refine ⟨P, F.finite_toSet, hb, ?_⟩
  have hs : (triangleSupport F : Set HexVertex) = rgPlanarPatternSupport P := by
    ext v
    simp only [Finset.mem_coe,mem_triangleSupport_iff,rgPlanarPatternSupport,
      Set.mem_setOf_eq,P,eq_comm]
  rwa [← hs]

@[simp] theorem hmsosRgPatternOfEdges_edges (F : Finset (HexVertex × HexVertex))
    (ha hm hc hb) : hmsosRgPlanarEdges (hmsosRgPatternOfEdges F ha hm hc hb) = F := by
  apply Finset.coe_injective
  rw [hmsosRgPlanarEdges_coe]
  rfl

/-- Projection of a shared triangle makes two lifted edges share a
quotient triangle; partial matching then identifies their tile codes. -/
theorem rgGeometricLift_matching {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hm : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ P))
    (center : DiagonalPoint) (r : ℝ) (hr : 6*r < (n : ℕ)) :
    ∀ e ∈ rgGeometricLift P center r, ∀ f ∈ rgGeometricLift P center r,
      e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 → e = f := by
  intro e he f hf hshare
  have hE := (mem_rgGeometricLift P center r e).mp he
  have hF := (mem_rgGeometricLift P center r f).mp hf
  have hep : periodicTileEdge n Θ₁ Θ₂ (projectPeriodicTile n Θ₁ Θ₂ e) ∈
      periodicTilePattern n Θ₁ Θ₂ P := Finset.mem_image.mpr ⟨_,hE.2.2.2.2,rfl⟩
  have hfp : periodicTileEdge n Θ₁ Θ₂ (projectPeriodicTile n Θ₁ Θ₂ f) ∈
      periodicTilePattern n Θ₁ Θ₂ P := Finset.mem_image.mpr ⟨_,hF.2.2.2.2,rfl⟩
  have heq : periodicTileEdge n Θ₁ Θ₂ (projectPeriodicTile n Θ₁ Θ₂ e) =
      periodicTileEdge n Θ₁ Θ₂ (projectPeriodicTile n Θ₁ Θ₂ f) := by
    by_contra hne
    have hd := hm.2 _ hep _ hfp hne
    rw [periodicTileEdge_project n Θ₁ Θ₂ e hE.2.2.1,
      periodicTileEdge_project n Θ₁ Θ₂ f hF.2.2.1,Sym2.map_mk,Sym2.map_mk,
      Sym2.toFinset_mk_eq,Sym2.toFinset_mk_eq] at hd
    rcases hshare with h | h | h | h
    · exact Finset.disjoint_left.mp hd
        (by simp : quotientHex (diagonalLattice n Θ₁ Θ₂) e.1 ∈
          {quotientHex _ e.1,quotientHex _ e.2}) (by simp [h])
    · exact Finset.disjoint_left.mp hd
        (by simp : quotientHex (diagonalLattice n Θ₁ Θ₂) e.1 ∈
          {quotientHex _ e.1,quotientHex _ e.2}) (by simp [h])
    · exact Finset.disjoint_left.mp hd
        (by simp : quotientHex (diagonalLattice n Θ₁ Θ₂) e.2 ∈
          {quotientHex _ e.1,quotientHex _ e.2}) (by simp [h])
    · exact Finset.disjoint_left.mp hd
        (by simp : quotientHex (diagonalLattice n Θ₁ Θ₂) e.2 ∈
          {quotientHex _ e.1,quotientHex _ e.2}) (by simp [h])

  apply rgGeometricLift_injective P center r hr he hf
  exact periodicTileEdge_injective_black
    (projectPeriodicTile_black n Θ₁ Θ₂ e hE.2.2.1)
    (projectPeriodicTile_black n Θ₁ Θ₂ f hF.2.2.1) heq

/-- The inverse sorting rotation, on existing planar RG patterns. -/
def hmsosRgInverseRotate (P : RGPlanarPattern) : RGPlanarPattern := by
  let f := fun v => sortingRotateHex (sortingRotateHex v)
  let F := (hmsosRgPlanarEdges P).image (fun e => (f e.1,f e.2))
  have hf : Function.Injective f := sortingRotateHex_injective.comp sortingRotateHex_injective
  have ha : ∀ e ∈ F, honeycomb.Adj e.1 e.2 := by
    rintro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    exact sortingRotateHex_adj (sortingRotateHex_adj (P.1.2.1 a (P.2.1.mem_toFinset.mp ha)))
  have hm : ∀ e ∈ F, ∀ g ∈ F,
      e.1 = g.1 ∨ e.1 = g.2 ∨ e.2 = g.1 ∨ e.2 = g.2 → e = g := by
    intro e he g hg hs
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hg
    have hab : a = b := P.1.2.2 a (P.2.1.mem_toFinset.mp ha) b (P.2.1.mem_toFinset.mp hb)
      (hs.elim (fun h => Or.inl (hf h)) (fun h => h.elim
        (fun h => Or.inr (Or.inl (hf h))) (fun h => h.elim
          (fun h => Or.inr (Or.inr (Or.inl (hf h)))) (fun h => Or.inr (Or.inr (Or.inr (hf h)))))))
    exact congrArg (fun e => (f e.1,f e.2)) hab
  have hc : (honeycomb.induce (triangleSupport F : Set HexVertex)).Connected := by
    rw [triangleSupport_image_endpoints]
    exact connected_support_image _ (hmsosRgPlanarEdges_connected P) f
      (fun _ _ h => sortingRotateHex_adj (sortingRotateHex_adj h))
  refine hmsosRgPatternOfEdges F ha hm hc ?_
  intro e he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  exact P.blackFirst a (P.2.1.mem_toFinset.mp ha)

/-- Exact finite edges in the inverse-rotated generic carrier. -/
theorem hmsosRgInverseRotate_edges (P : RGPlanarPattern) :
    hmsosRgPlanarEdges (hmsosRgInverseRotate P) =
      (hmsosRgPlanarEdges P).image (fun e => sortingRotateEdge (sortingRotateEdge e)) := by
  unfold hmsosRgInverseRotate
  rw [hmsosRgPatternOfEdges_edges]
  rfl

end
end TiltedIsing.Impl.RG
