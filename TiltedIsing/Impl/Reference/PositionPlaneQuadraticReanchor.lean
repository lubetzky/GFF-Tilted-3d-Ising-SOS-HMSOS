-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellContacts

/-! # Reanchoring in the plane quadratic Taylor block -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Reanchoring a plane row at either field before the Taylor extraction
gives the same signed measure pinned at the first field. -/
theorem nativePositionQuadraticReanchorP_map
    (i : Fin 2 ⊕ Fin 0) (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    nativePositionTrimGeometryP.quadraticReanchor
      (μ.map (referenceUV_reanchor i)) =
    nativePositionTrimGeometryP.quadraticReanchor μ := by
  ext s hs
  let pin : Fin 2 ⊕ Fin 0 := .inl 0
  change ((μ.map (referenceUV_reanchor i)).map (referenceUV_reanchor pin)) s =
    (μ.map (referenceUV_reanchor pin)) s
  rw [VectorMeasure.map_apply _ (referenceUV_reanchor_measurable pin) hs,
    VectorMeasure.map_apply μ (referenceUV_reanchor_measurable i)
      (referenceUV_reanchor_measurable pin hs),
    VectorMeasure.map_apply μ (referenceUV_reanchor_measurable pin) hs,
    ← Set.preimage_comp]
  exact congrArg (fun f => μ (f ⁻¹' s))
    (funext fun x => referenceUV_reanchor_reanchor i pin x)

/-- Both the quadratic constant and the signed slope use the same pinned
measure, so a preliminary change of pin preserves every quadratic readout. -/
theorem nativePositionQuadraticContactAmplitudeP_map_reanchor
    {dirs : Fin 2 → List (Fin 2)} (tr : NativePositionTrim 2 0 dirs)
    (i : Fin 2 ⊕ Fin 0) (raw : Fin 2 → Bool × Bool) (ζ : ℂ)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (β : Fin 2 → Bool × Bool) (slope : Option (Fin 2 × Fin 2)) :
    nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP raw ζ
      (μ.map (referenceUV_reanchor i)) (.inl (β, slope)) =
    nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP raw ζ μ
      (.inl (β, slope)) := by
  have h := nativePositionQuadraticReanchorP_map i μ
  have hcontact :
      nativePositionQuadraticContact nativePositionTrimGeometryP
          (μ.map (referenceUV_reanchor i)) =
        nativePositionQuadraticContact nativePositionTrimGeometryP μ := by
    simp only [nativePositionQuadraticContact, h]
  have hslope (axis : Fin 2) :
      nativePositionQuadraticSlopeContact nativePositionTrimGeometryP
          (μ.map (referenceUV_reanchor i)) axis =
        nativePositionQuadraticSlopeContact nativePositionTrimGeometryP μ axis := by
    simp only [nativePositionQuadraticSlopeContact, h]
  suffices hAmplitudes : tr.contactAmplitudes nativePositionTrimGeometryP
      (μ.map (referenceUV_reanchor i)) = tr.contactAmplitudes nativePositionTrimGeometryP μ by
    unfold nativePositionContactAmplitude
    rw [hAmplitudes]
  cases tr with
  | keep => rfl
  | quadratic => simp only [NativePositionTrim.contactAmplitudes, hcontact, hslope]
  | slope => simp only [NativePositionTrim.contactAmplitudes, hcontact]
  | quartic hf => omega
  | marked hf hm => omega

end TiltedIsing.Impl.Reference.Packet7R1
