-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SosRgTemperatureCoefficients
import TiltedIsing.Impl.RG.HmsosRgPlanarCoefficients
import TiltedIsing.Impl.Sos.PlanarHistoryTranslationTests

/-! # Translation of the native SOS planar coefficients -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Sos Tetris
open scoped ENNReal

private theorem planarParts_eq_at_reference (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : RGPlanarPattern) (φ : PlanarFootprintReference)
    (hφ : P.1.1 ⊆ φ.tiling) :
    sosRGPlanarParts β P =
      (sosPlanarEnlargedCoefficientAt φ β (hmsosRgPlanarEdges P),
        sosPlanarEnlargedThinCoefficientAt φ β (hmsosRgPlanarEdges P),
        sosPlanarEnlargedFatCoefficientAt φ β (hmsosRgPlanarEdges P)) := by
  classical
  have he : ∃ ψ : PlanarFootprintReference, (hmsosRgPlanarEdges P : Set _) ⊆ ψ.tiling :=
    ⟨φ, by rwa [hmsosRgPlanarEdges_coe]⟩
  rw [sosRGPlanarParts, dite_eq_left he]
  exact sosPlanarEnlargedParts_eq_literal _ hR _ φ (by rwa [hmsosRgPlanarEdges_coe])

/-- Translation transports the full, thin, and fat canonical SOS parts
on the generic planar carrier, including the zero nonextendable branch. -/
theorem sosRgTemperaturePlanarParts_translation (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P Q : RGPlanarPattern) (h : rgPlanarTranslationRelated P Q) :
    sosRGPlanarParts β P = sosRGPlanarParts β Q := by
  classical
  obtain ⟨t, ht⟩ := h
  by_cases he : HmsosRgPlanarExtendable P
  · obtain ⟨φ, hφ⟩ := he
    let v : Cube := (-t.1, -t.2, 0)
    have hv : -diagProj v = t := by ext <;> simp [v, diagProj]
    have hshift : planarHistory_referenceShift v φ = latticeShiftReference v φ := rfl
    have hψ : Q.1.1 ⊆ (planarHistory_referenceShift v φ).tiling := by
      rw [hshift, ht]
      rintro e ⟨f, hf, rfl⟩
      change translatedEdge t f ∈ _
      rw [← hv]
      exact (latticeShiftReference_tiling v φ f).mpr (hφ hf)
    have heq : hmsosRgPlanarEdges Q = (hmsosRgPlanarEdges P).image (planarHistory_tileShift v) := by
      rw [hmsosRgPlanarEdges_translation P Q t ht, planarHistory_tileShift, hv]
      simp only [translatedPattern, Equiv.finsetCongr_apply, Finset.map_eq_image, edgeTranslationEquiv]
      rfl
    rw [planarParts_eq_at_reference β hR P φ hφ,
      planarParts_eq_at_reference β hR Q (planarHistory_referenceShift v φ) hψ, heq]
    obtain ⟨hf, ht', hh⟩ := sosPlanarEnlargedParts_translation v φ β (hmsosRgPlanarEdges P)
    exact (Prod.ext hf (Prod.ext ht' hh)).symm
  · have hback : P.1.1 = rgTranslatePlanarEdge (-t) '' Q.1.1 := by
      rw [ht, Set.image_image]
      have hf : rgTranslatePlanarEdge (-t) ∘ rgTranslatePlanarEdge t = id := by
        funext e
        exact translatedEdge_inverse t e
      rw [show (fun e => rgTranslatePlanarEdge (-t) (rgTranslatePlanarEdge t e)) = id from hf,
        Set.image_id]
    have hQ : ¬ HmsosRgPlanarExtendable Q := fun hQ =>
      he (hmsosRgPlanarExtendable_translate Q P (-t) hback hQ)
    have hP' : ¬ ∃ φ : PlanarFootprintReference, (hmsosRgPlanarEdges P : Set _) ⊆ φ.tiling := by
      rw [hmsosRgPlanarEdges_coe]
      exact he
    have hQ' : ¬ ∃ φ : PlanarFootprintReference, (hmsosRgPlanarEdges Q : Set _) ⊆ φ.tiling := by
      rw [hmsosRgPlanarEdges_coe]
      exact hQ
    simp only [sosRGPlanarParts, dite_eq_right hP', dite_eq_right hQ']

end TiltedIsing.Impl.RG
