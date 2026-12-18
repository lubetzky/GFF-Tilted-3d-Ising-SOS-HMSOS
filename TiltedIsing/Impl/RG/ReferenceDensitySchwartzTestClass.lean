-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensitySchwartzSamples
import Mathlib.Tactic

/-! # Translations and linear combinations of the tests -/

public section

open MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace

namespace TiltedIsing.Impl.RG

/-- A fixed spatial translation preserves the Fourier support condition. -/
theorem referenceDensitySchwartzTranslate_fourier_support_subset
    (f : SchwartzMap ReferenceDensityGreenPlane ℂ) (a : ReferenceDensityGreenPlane) :
    tsupport (𝓕 ((f.compSubConstCLM ℂ a) : ReferenceDensityGreenPlane → ℂ)) ⊆
      tsupport (𝓕 (f : ReferenceDensityGreenPlane → ℂ)) := by
  have he : ((f.compSubConstCLM ℂ a) : ReferenceDensityGreenPlane → ℂ) =
      (f : ReferenceDensityGreenPlane → ℂ) ∘ (fun x => x + -a) := by
    funext x
    simp [Function.comp_apply, sub_eq_add_neg]
  rw [he]
  change tsupport (VectorFourier.fourierIntegral Real.fourierChar volume
    (innerₗ ReferenceDensityGreenPlane) ((f : ReferenceDensityGreenPlane → ℂ) ∘ fun x => x + -a)) ⊆ _
  rw [VectorFourier.fourierIntegral_comp_add_right]
  exact tsupport_smul_subset_right _ _

/-- Linear combinations of two translated chiral tests have Fourier
support in the union of the original Fourier supports. -/
theorem referenceDensitySchwartzLinearCombination_fourier_support_subset
    (f g : SchwartzMap ReferenceDensityGreenPlane ℂ) (s t : ℂ)
    (a b : ReferenceDensityGreenPlane) :
    tsupport (𝓕 ((s • f.compSubConstCLM ℂ a + t • g.compSubConstCLM ℂ b) :
      ReferenceDensityGreenPlane → ℂ)) ⊆
      tsupport (𝓕 (f : ReferenceDensityGreenPlane → ℂ)) ∪
        tsupport (𝓕 (g : ReferenceDensityGreenPlane → ℂ)) := by
  let F := f.compSubConstCLM ℂ a
  let G := g.compSubConstCLM ℂ b
  change tsupport (𝓕 ((s • F + t • G : SchwartzMap ReferenceDensityGreenPlane ℂ) :
    ReferenceDensityGreenPlane → ℂ)) ⊆ _
  simp only [← SchwartzMap.fourier_coe, FourierTransform.fourier_add, FourierTransform.fourier_smul]
  let F' : SchwartzMap ReferenceDensityGreenPlane ℂ := 𝓕 F
  let G' : SchwartzMap ReferenceDensityGreenPlane ℂ := 𝓕 G
  change tsupport (fun x => s • F' x + t • G' x) ⊆ _
  refine (tsupport_add (fun x => s • F' x) (fun x => t • G' x)).trans (union_subset_union ?_ ?_)
  · exact (tsupport_smul_subset_right (fun _ => s) (F' : ReferenceDensityGreenPlane → ℂ)).trans
      (referenceDensitySchwartzTranslate_fourier_support_subset f a)
  · exact (tsupport_smul_subset_right (fun _ => t) (G' : ReferenceDensityGreenPlane → ℂ)).trans
      (referenceDensitySchwartzTranslate_fourier_support_subset g b)

end TiltedIsing.Impl.RG
