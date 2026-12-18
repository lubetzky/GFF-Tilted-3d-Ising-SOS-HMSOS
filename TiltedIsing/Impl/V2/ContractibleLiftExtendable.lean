-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgPlanarCoefficients
import TiltedIsing.Impl.Lozenge.GeometryLatticePattern

/-! # Extendability of translated planar patterns -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- An HMSOS reference extends a planar pattern exactly when some reference extends its
translate (Definition 1.7 [`def:patterns`]; the proof of Theorem 2 [`thm:rg-typical`]). -/
theorem hmsosRgPlanarExtendable_iff_of_translationRelated {Q Q' : RGPlanarPattern}
    (h : rgPlanarTranslationRelated Q Q') :
    HmsosRgPlanarExtendable Q ↔ HmsosRgPlanarExtendable Q' := by
  obtain ⟨t, ht⟩ := h
  have hinv : rgTranslatePlanarEdge (-t) ∘ rgTranslatePlanarEdge t = id :=
    funext (translatedEdge_inverse t)
  have hback : Q.1.1 = rgTranslatePlanarEdge (-t) '' Q'.1.1 := by
    rw [ht, Set.image_image]
    change Q.1.1 = (rgTranslatePlanarEdge (-t) ∘ rgTranslatePlanarEdge t) '' Q.1.1
    rw [hinv, Set.image_id]
  exact ⟨hmsosRgPlanarExtendable_translate Q Q' t ht,
    hmsosRgPlanarExtendable_translate Q' Q (-t) hback⟩

end TiltedIsing.Impl.RG
