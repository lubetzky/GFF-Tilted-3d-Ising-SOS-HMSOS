-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRegularTranslation
import TiltedIsing.Impl.RG.FirstNodeFatness
import TiltedIsing.Impl.RG.TorusFirstStepImagePatchBudget
import TiltedIsing.Impl.RG.FirstIntegrationAnchoring
import TiltedIsing.Impl.Lozenge.GeometryFatCoverageClosure
import Mathlib.Tactic

/-! # Transport the planar pressure geometry to a regular torus lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped Classical

private theorem coverageRegion_of_translate (S : Finset HexVertex) (d : HexCoord) :
    coverageRegion (S.image (translateHex d)) = (fun x => x + realHex d) '' coverageRegion S := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    let z := x - realHex d
    have hz : z + realHex d = x := sub_add_cancel _ _
    have hmem := (mem_triangleRegion_translate d y z).mp (hz ▸ hx)
    exact ⟨z,Set.mem_iUnion₂.mpr ⟨y,hy,hmem⟩,hz⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨v,hv,hz⟩ := Set.mem_iUnion₂.mp hz
    exact Set.mem_iUnion₂.mpr ⟨translateHex d v,Finset.mem_image.mpr ⟨v,hv,rfl⟩,
      (mem_triangleRegion_translate d v z).mpr hz⟩

private theorem rgPlanarPattern_region_eq_coverage (P : RGPlanarPattern) :
    coveredRegion P.1.1 = coverageRegion (rgPlanarPatternSupportFinset P) := by
  rw [← P.2.1.coe_toFinset]
  exact (coverageRegion_triangleSupport (rgPlanarPatternEdges P)).symm

/-- If a regular torus input has a nonzero fat coefficient, its chosen
embedded planar lift has the fat support used in the canonical patch
packing estimate. The transport uses the support of the whole input,
including all its connecting triangles. -/
theorem vacuumRegularProjectedPattern_isFat_of_torusFatPart
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (t : RGTorusPattern T)
    (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (rgPlanarPatternSupportFinset P : Set HexVertex))
    (hproject : torusFirstTrees_projectPlanarPattern T P hi = t)
    (hsmall : (rgPlanarPatternSize P : ℝ) < (18*D.shapeConstant)⁻¹ * (T.scale : ℝ))
    (hc : (rgTorusPatternSize t : ℝ) < D.cstar*(T.scale : ℝ))
    (hfat : Q.torusFatPart T hT t ≠ 0)
    (ε R : {x : ℝ // 0 < x}) (he : D.epsilon β ≤ ε.val) (hr : R.val ≤ D.fatRadius β/2) :
    IsFat (coveredRegion ((firstNodePattern P).tiles : Set _)) ε R := by
  let t₀ : TorusFirstTreesSmallPattern D T := ⟨t,hc⟩
  let P₀ := D.planarLift T hT t hc
  have hi₀ := torusFirstTrees_canonicalLift_injective D T hT t₀
  have ht₀ := torusFirstTrees_project_canonicalLift D T hT t₀
  have hprojection :
      (rgPlanarPatternSupportFinset P₀).image (quotientHex (rgPeriodLattice T.basis)) =
        (rgPlanarPatternSupportFinset P).image (quotientHex (rgPeriodLattice T.basis)) := by
    rw [← torusFirstStep_projectedPattern_support_eq T P₀ hi₀,
      ← torusFirstStep_projectedPattern_support_eq T P hi, hproject]
    exact congrArg rgTorusPatternSupport ht₀
  have hfat₀ : Q.planarFatPart P₀ ≠ 0 := by
    rwa [(Q.planar_common_bulk T hT t hc).2]
  have hF := firstNodePattern_isFat_of_fat D β hβ ξ hξ P₀ (Q.planar_fat_support P₀ hfat₀) ε R he hr
  obtain ⟨d,hs⟩ := vacuumRegularSupport_eq_translate_of_projectedSupport D hT P₀ P hsmall hi hprojection
  rw [firstNodePattern_region, rgPlanarPattern_region_eq_coverage] at hF ⊢
  rw [← hs, coverageRegion_of_translate]
  exact firstIntegration_isFat_image_add hF _

end TiltedIsing.Impl.RG.Packet3

