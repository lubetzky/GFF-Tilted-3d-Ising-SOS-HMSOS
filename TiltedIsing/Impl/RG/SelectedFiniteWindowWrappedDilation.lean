-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
import TiltedIsing.Impl.Reference.SelectedCenteredProjectedWrap
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure

/-! # Real dilation commutes with the signed central-cell projection -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference.Packet7R1

/-- Signed pinning commutes with scaling the torus and every coordinate by
the same positive factor. The character used to weight the pin is unchanged. -/
theorem finiteWindow_wrappedCoefficient_map_smul {f q : ℕ}
    (L s : ℝ) (hs : 0 < s) [Fact (0 < L)] [Fact (0 < s*L)] (a : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :
    (referenceUV_wrappedCoefficientReanchor L a μ).map (fun x => s • x) =
      referenceUV_wrappedCoefficientReanchor (s*L) a (μ.map (fun x => s • x)) := by
  let E (x : (Fin f ⊕ Fin q) → ℝ × ℝ) := s • x
  have hE : Measurable E := measurable_const_smul _
  have hpos : E ⁻¹' referenceUV_positiveWrap (s*L) a = referenceUV_positiveWrap L a := by
    ext x
    change referenceUV_liftSign (referenceUV_wrapImages (s*L) a (fun i => s • x i)) = 1 ↔
      referenceUV_liftSign (referenceUV_wrapImages L a x) = 1
    rw [(nativeCenteredProjectedWrap_dilate s L hs a x).2]
  have hwrap : referenceUV_wrapReanchor (s*L) a ∘ E = E ∘ referenceUV_wrapReanchor L a := by
    funext x i
    exact (nativeCenteredProjectedWrap_dilate s L hs a x).1 i
  change ((μ.restrict _ - μ.restrict _).map (referenceUV_wrapReanchor L a)).map E =
    (((μ.map E).restrict _ - (μ.map E).restrict _).map (referenceUV_wrapReanchor (s*L) a))
  have hS := referenceUV_positiveWrap_measurable (s*L) a
  have hsub (u v : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :
      (u - v).map E = u.map E - v.map E := map_sub (VectorMeasure.mapGm E) u v
  rw [VectorMeasure.restrict_map μ hE hS, VectorMeasure.restrict_map μ hE hS.compl,
    preimage_compl, hpos, ← hsub,
    vmap_map _ hE (referenceUV_wrapReanchor_measurable (s*L) a),
    vmap_map _ (referenceUV_wrapReanchor_measurable L a) hE, hwrap]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
