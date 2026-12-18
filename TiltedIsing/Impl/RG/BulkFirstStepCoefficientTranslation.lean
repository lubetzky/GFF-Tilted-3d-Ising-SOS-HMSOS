-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalFamily
import Mathlib.Tactic

/-! # Translation invariance of the actual signed thin/fat split

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Translation invariance is inherited from the actual
admissible coefficients, because the signed truncation threshold depends
only on pattern size. No translation invariance of a chosen certificate
or of its envelope is assumed.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Translation of both endpoints is an injective map on physical
edges. This includes the color labels of their endpoints. -/
theorem firstBulkTranslatePlanarEdge_injective (z : HexCoord) :
    Function.Injective (rgTranslatePlanarEdge z) := by
  intro e f h
  simpa [rgTranslatePlanarEdge,translateHex,Prod.ext_iff] using h

/-- Translated planar patterns have the same actual number of dimers. -/
theorem firstBulkPlanarPatternSize_eq_of_translation (P P' : RGPlanarPattern)
    (h : rgPlanarTranslationRelated P P') :
    rgPlanarPatternSize P' = rgPlanarPatternSize P := by
  obtain ⟨z,hz⟩ := h
  unfold rgPlanarPatternSize
  rw [hz]
  exact Set.ncard_image_of_injective _ (firstBulkTranslatePlanarEdge_injective z)

/-- Both signed parts of the actual canonical coefficient are
translation invariant. The certificate fields are identified with the
source signed truncation before applying coefficient invariance. -/
theorem firstBulkPlanarSplit_eq_of_translation
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (P P' : RGPlanarPattern) (h : rgPlanarTranslationRelated P P') :
    Q.planarThinPart P = Q.planarThinPart P' ∧
      Q.planarFatPart P = Q.planarFatPart P' := by
  have hc := F.planar_translation_invariant β hβ ξ hξ P P' h
  have hs := firstBulkPlanarPatternSize_eq_of_translation P P' h
  constructor
  · rw [Q.planar_thin_part_definition,Q.planar_thin_part_definition,hc,hs]
  · rw [Q.planar_fat_part_definition,Q.planar_fat_part_definition,hc,hs]

end TiltedIsing.Impl.RG
