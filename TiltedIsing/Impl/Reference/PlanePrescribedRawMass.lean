-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
import TiltedIsing.Impl.Reference.PlaneRawShellMass
import Mathlib.Tactic

/-! # Undivided ordinary rows on an actual mixed prefix -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Read the undivided carry and Wick mass from the next stored family on
the same calendar. All prescribed contact rows contribute nonnegative
mass to that family. -/
theorem nativePositionPlanePrescribedTrack_ordinaryRawMass_le
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (seed : NativePositionWords base.2)
    (entry : ℕ → ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ)) (j : ℕ)
    (κ A ρ : ℝ) (hA : 0 ≤ A)
    (hζ : (entry j).2.1 ≠ 0) (hReserve : A * Real.sqrt ‖(entry j).2.1‖ ≤ ρ) :
    let Y := nativePositionPlanePrescribedTrack base D 0 seed entry
    let L := (nativePositionTrackLabels base j).2
    let B := (nativePositionTrackLabels base (j+1)).2
    let R : ℝ := ((2 : ℝ)^(j+1))⁻¹
    let G := nativePositionShellGeometryPAtRatio D j (entry j).1
    let raw := nativePositionShellCoefficients L nativePositionLocalWordLabels G
      nativePositionTrimGeometryP (1+(entry j).1) 1 (Y j) 0
    let M width := nativeJetPlaneFamilyMass (B.degree 0) κ width R R (B.directions 0)
    M A (raw 0) ≤ M ρ (Y (j+1) 0) := by
  intro Y L B R G raw M
  let rows := nativePositionShellCoefficients L nativePositionLocalWordLabels G
    nativePositionTrimGeometryP (1+(entry j).1) (entry j).2.1 (Y j)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRaw : M A (raw 0) ≤ M ρ (rows 0 0) :=
    nativePositionShellCoefficients_ordinary_rawMass_le_of_degreeReserve L
      nativePositionLocalWordLabels G nativePositionTrimGeometryP (1+(entry j).1)
      (entry j).2.1 hζ (Y j) κ A ρ R hA hR hReserve
  refine hRaw.trans ?_
  have hY : Y (j+1) = rows (nativePositionContactAtoms nativePositionLocalWordLabels (entry j).2.2) := by
    change nativePositionPlanePrescribedTrack base D 0 seed entry (j+1) = _
    rw [nativePositionPlanePrescribedTrack, Nat.zero_add]
  rw [hY]
  unfold M nativeJetPlaneFamilyMass
  apply ENNReal.tsum_le_tsum
  intro l
  apply mul_le_mul' le_rfl
  cases l with
  | carry h b => exact le_rfl
  | wick n p K hK b => exact le_rfl
  | contact l =>
    change (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
      ∂((0 : NativePositionWords nativePositionLocalWordLabels) 0 l).variation) ≤ _
    simp

end TiltedIsing.Impl.Reference.Packet7R1
