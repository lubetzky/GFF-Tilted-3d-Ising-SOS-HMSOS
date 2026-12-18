-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryMass
public import TiltedIsing.Impl.Reference.PlaneBirthTrackOn
import all TiltedIsing.Impl.Reference.PositionPlaneDiracTrim
import Mathlib.Tactic

/-! # Transport of the ordinary and marked inputs of a birth column -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

universe u

/-- Position halving acts separately on the ordinary and marked sectors
when the centered column is reassembled. -/
theorem nativePositionPlaneWords_half_column
    {I J : Fin 2 → Type u} (A : NativePositionWordLabels I) (B : NativePositionWordLabels J)
    (U : NativePositionWords A) (V : NativePositionWords B) :
    nativePositionPlaneWords_half (nativeColumnLabels A B) (nativeColumnWords A B (U 0) (V 1)) =
      nativeColumnWords A B (nativePositionPlaneWords_half A U 0)
        (nativePositionPlaneWords_half B V 1) := by
  funext m
  fin_cases m <;> rfl

/-- The coincident marked birth atom has engineering factor one under
position halving. The ordinary sector is transported in its own units. -/
theorem nativePositionPlaneWords_half_seed
    {I : Fin 2 → Type*} (A : NativePositionWordLabels I)
    (U : NativePositionWords A) (χ : Bool) (a : ℂ) :
    nativePositionPlaneWords_half (nativeSeedLabels A χ) (nativeSeedWords A χ (U 0) a) =
      nativeSeedWords A χ (nativePositionPlaneWords_half A U 0) a := by
  funext m
  fin_cases m
  · rfl
  · funext l
    let X := (Fin 2 ⊕ Fin 1) → ℝ × ℝ
    change ((Real.sqrt (1/2))^2 *
      (1/2 : ℝ)^(ordinaryJetOrder (fun _ : Fin 2 => []) + 1) / (1/2 : ℝ)^2) •
        ((VectorMeasure.dirac (0 : X) a).map (fun x : X => (1/2 : ℝ) • x)) =
      VectorMeasure.dirac (0 : X) a
    rw [map_dirac' _ (by fun_prop : Measurable (fun x : X => (1/2 : ℝ) • x)), smul_zero,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
    have hOrder : ordinaryJetOrder (fun _ : Fin 2 => []) = 0 := by simp [ordinaryJetOrder]
    rw [hOrder]
    norm_num

end TiltedIsing.Impl.Reference.Packet7R1
