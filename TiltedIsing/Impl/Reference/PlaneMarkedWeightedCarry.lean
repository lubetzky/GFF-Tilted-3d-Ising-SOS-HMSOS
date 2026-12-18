-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneTrimDifference
import TiltedIsing.Impl.Reference.PlaneMarkedTrimComplexScale
import TiltedIsing.Impl.Reference.PlaneShellDilationMoments

/-! # Marked carry with distinct relevant inputs -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The first common shell pays the Taylor price for relevant marked words.
The estimate also applies to the difference of two already converted words. -/
theorem NativePositionTrim.marked_carry_difference_le_of_weighted
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f 1 dirs)
    (hf : 0 < f) (he : Even f) (κ ρ R : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hR : 0 < R)
    (U V : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (hU : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂U.variation) < ⊤)
    (hV : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂V.variation) < ⊤)
    (d : ℂ) (hd : ‖d‖ ≤ 17/16) :
    (∑' b, nativePositionPlaneLabelMass κ ρ (R/2) (tr.directions b)
        (tr.measure nativePositionTrimGeometryP (d^(f/2) • U) b -
          tr.measure nativePositionTrimGeometryP (d^(f/2) • V) b)) ≤
      (if 3 ≤ f/2 + (ordinaryJetOrder dirs + 1) then (3/5 : ℝ≥0∞)
        else 32 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ)) *
      nativePositionPlaneLabelMass κ ρ R dirs (U - V) := by
  have hUV : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U - V).variation) < ⊤ := by
    refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_lt ?_
    rw [lintegral_add_measure]
    exact ENNReal.add_lt_top.mpr ⟨hU, hV⟩
  obtain ⟨hFinU, hLinU, _⟩ := planeTrimCoordinateMoments_of_scaledSteinerMass U hf κ R hκ.le hR hU
  obtain ⟨hFinV, hLinV, _⟩ := planeTrimCoordinateMoments_of_scaledSteinerMass V hf κ R hκ.le hR hV
  obtain ⟨hFinUV, hLinUV, _⟩ :=
    planeTrimCoordinateMoments_of_scaledSteinerMass (U - V) hf κ R hκ.le hR hUV
  letI := hFinU
  letI := hFinV
  letI := hFinUV
  have hrow (b : tr.Branch) :
      tr.measure nativePositionTrimGeometryP (d^(f/2) • U) b -
        tr.measure nativePositionTrimGeometryP (d^(f/2) • V) b =
      tr.measure nativePositionTrimGeometryP (d^(f/2) • (U - V)) b := by
    rw [tr.marked_measure_plane_complex_smul U hLinU, tr.marked_measure_plane_complex_smul V hLinV,
      tr.marked_measure_plane_complex_smul (U - V) hLinUV, ← smul_sub,
      tr.plane_measure_sub_of_weighted R κ hR hκ U V hU hV]
  simp_rw [hrow]
  simpa only [inv_one, one_mul, one_pow, one_smul] using
    nativePositionPlaneTrim_mass_le tr hf he κ ρ R hκ hρ hR d 1
      (by simpa only [inv_one, one_mul] using hd) (U - V) hFinUV

end TiltedIsing.Impl.Reference.Packet7R1
