-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgQuotientGeometry

/-! # Fixed sorting-coordinate convention for the RG planar family

The planar coefficients in the proof of Lemma 4.10 [`lem:periodic-locality`] use the cyclically sorted
physical coordinates. The generic edge projection at Remark 4.5 [`rem:rg-sources`] uses
the physical diagonal chart. We explicitly rotate the existing planar
carrier, rather than assuming rotation invariance of the coefficients.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical
local instance hmsosRgCoordTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Forward sorting rotation of a generic planar pattern. -/
def hmsosRgRotate (P : RGPlanarPattern) : RGPlanarPattern := by
  let F := (hmsosRgPlanarEdges P).image sortingRotateEdge
  have ha : ∀ e ∈ F, honeycomb.Adj e.1 e.2 := by
    rintro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact sortingRotateHex_adj (P.1.2.1 f (P.2.1.mem_toFinset.mp hf))
  have hm : ∀ e ∈ F, ∀ f ∈ F,
      e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 → e = f := by
    rintro e he f hf hh
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hf
    have hab : a = b := P.1.2.2 a (P.2.1.mem_toFinset.mp ha) b (P.2.1.mem_toFinset.mp hb)
      (hh.elim (fun h => Or.inl (sortingRotateHex_injective h)) (fun h => h.elim
        (fun h => Or.inr (Or.inl (sortingRotateHex_injective h))) (fun h => h.elim
          (fun h => Or.inr (Or.inr (Or.inl (sortingRotateHex_injective h))))
          (fun h => Or.inr (Or.inr (Or.inr (sortingRotateHex_injective h)))))))
    exact congrArg sortingRotateEdge hab
  have hc : (honeycomb.induce (triangleSupport F : Set HexVertex)).Connected := by
    rw [show F = (hmsosRgPlanarEdges P).image
      (fun e => (sortingRotateHex e.1,sortingRotateHex e.2)) from rfl,
      triangleSupport_image_endpoints]
    exact connected_support_image _ (hmsosRgPlanarEdges_connected P) sortingRotateHex
      (fun _ _ h => sortingRotateHex_adj h)
  refine hmsosRgPatternOfEdges F ha hm hc ?_
  intro e he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
  exact P.blackFirst f (P.2.1.mem_toFinset.mp hf)

@[simp] theorem hmsosRgRotate_edges (P : RGPlanarPattern) :
    hmsosRgPlanarEdges (hmsosRgRotate P) = (hmsosRgPlanarEdges P).image sortingRotateEdge := by
  unfold hmsosRgRotate
  rw [hmsosRgPatternOfEdges_edges]

@[simp] theorem hmsosRgRotate_inverse (P : RGPlanarPattern) :
    hmsosRgRotate (hmsosRgInverseRotate P) = P := by
  apply hmsosRgPlanarEdges_injective
  simp only [hmsosRgRotate_edges,hmsosRgInverseRotate_edges,Finset.image_image,
    Function.comp_def,sortingRotateEdge_cube]
  simp

@[simp] theorem hmsosRgInverseRotate_rotate (P : RGPlanarPattern) :
    hmsosRgInverseRotate (hmsosRgRotate P) = P := by
  apply hmsosRgPlanarEdges_injective
  simp only [hmsosRgInverseRotate_edges,hmsosRgRotate_edges,Finset.image_image,
    Function.comp_def,sortingRotateEdge_cube]
  simp

/-- The coordinate change is a bijection of the whole partial-matching carrier. -/
def hmsosRgRotationEquiv : RGPlanarPattern ≃ RGPlanarPattern where
  toFun := hmsosRgRotate
  invFun := hmsosRgInverseRotate
  left_inv := hmsosRgInverseRotate_rotate
  right_inv := hmsosRgRotate_inverse

@[simp] theorem hmsosRgRotate_size (P : RGPlanarPattern) :
    rgPlanarPatternSize (hmsosRgRotate P) = rgPlanarPatternSize P := by
  rw [← hmsosRgPlanarEdges_card,hmsosRgRotate_edges,
    Finset.card_image_of_injective _ sortingRotateEdge_injective,hmsosRgPlanarEdges_card]

@[simp] theorem hmsosRgInverseRotate_size (P : RGPlanarPattern) :
    rgPlanarPatternSize (hmsosRgInverseRotate P) = rgPlanarPatternSize P := by
  have h := hmsosRgRotate_size (hmsosRgInverseRotate P)
  rw [hmsosRgRotate_inverse] at h
  exact h.symm

/-- Rotation preserves the actual closed covered region and fatness parameters. -/
theorem hmsosRgRotate_fat (P : RGPlanarPattern) (ε r : {x : ℝ // 0 < x})
    (h : IsFatSupportPattern ε r P.1) : IsFatSupportPattern ε r (hmsosRgRotate P).1 := by
  refine ⟨(hmsosRgRotate P).2.1,?_⟩
  change IsFat (coveredRegion _) ε r
  have hreg : coveredRegion (hmsosRgRotate P).1.1 =
      sortingPlaneRotation '' coveredRegion P.1.1 := by
    rw [← hmsosRgPlanarEdges_coe,hmsosRgRotate_edges,canonicalCoveredRegion_rotation,
      hmsosRgPlanarEdges_coe]
  rw [hreg]
  exact canonicalIsFat_sortingRotation h.2

/-- A black-anchored small physical lift projects by the generic unrotated
edge-orbit map after this fixed coordinate change. -/
theorem HmsosRgSmallLift.generic_projects (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : RGTorusPattern T)
    (L : HmsosRgSmallLift (hmsosRgPattern T n Θ₁ Θ₂ hL P.1)) :
    ∀ e, e ∈ P.1 ↔ ∃ f ∈ (hmsosRgRotate L.pattern).1.1,
      e = rgPlanarEdgeOrbit T f := by
  have hcode (f : HexVertex × HexVertex) (hf : f.1.2 = true) :
      hmsosRgTile T n Θ₁ Θ₂ hL (rgPlanarEdgeOrbit T f) = projectPeriodicTile n Θ₁ Θ₂ f := by
    apply Prod.ext
    · change rgQuotientVertexEquiv hL (quotientHex _ (if f.1.2 then f.1 else blackVertex f.2.1)) = _
      rw [hf,if_pos rfl,hmsosRgVertex_mk]
      simp only [projectPeriodicTile,hf,ite_true]
    · rfl
  have hproj : (hmsosRgPlanarEdges (hmsosRgRotate L.pattern)).image
      (rgPlanarEdgeOrbit T) = P.1 := by
    apply hmsosRgPattern_injective T n Θ₁ Θ₂ hL
    rw [hmsosRgPattern,hmsosRgRotate_edges,Finset.image_image,Finset.image_image]
    calc
      _ = (hmsosRgPlanarEdges L.pattern).image
          (fun f => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge f)) := by
        apply Finset.image_congr
        intro f hf
        exact hcode (sortingRotateEdge f) (L.black f hf)
      _ = _ := L.projects
  intro e
  have hm := (Finset.ext_iff.mp hproj e).symm
  rw [Finset.mem_image] at hm
  simpa only [← hmsosRgPlanarEdges_coe,Finset.mem_coe,eq_comm] using hm

end
end TiltedIsing.Impl.RG
