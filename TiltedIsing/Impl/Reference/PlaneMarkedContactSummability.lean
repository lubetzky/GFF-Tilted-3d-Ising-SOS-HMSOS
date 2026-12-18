-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedContactRows
import all TiltedIsing.Impl.Reference.PositionContactVariation
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import TiltedIsing.Impl.Reference.PositionShellFinite
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

/-! # Absolute summability of the signed plane contact rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A marked contact reads only a two-field coefficient of derivative order zero.
Its mass therefore carries precisely the square of the degree weight. -/
theorem nativePositionMarkedContactAmplitudeP_enorm_le_of_mass
    {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 1 dirs) (κ R a : ℝ)
    (hκ : 0 ≤ κ) (hR : 0 < R) (ha : 0 < a)
    (β : Fin f → Bool × Bool) (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (l : NativePositionLocalLabel 1) :
    ‖nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1 U l‖ₑ ≤
      ENNReal.ofReal ((a^2)⁻¹) *
        (ENNReal.ofReal (a^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs + 1) / R^2) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂U.variation) := by
  classical
  cases trim with
  | keep =>
    unfold nativePositionContactAmplitude
    split <;> simp [NativePositionTrim.contactAmplitudes]
  | quadratic _ hm _ => omega
  | slope _ hm _ => omega
  | quartic _ hm _ => omega
  | marked hf hm horder =>
    subst f
    have hRead : nativePositionContactAmplitude (.marked rfl hm horder)
        nativePositionTrimGeometryP β 1 U l =
        nativePositionQuadraticContactSign β l (fun _ => []) (fun _ => []) * U Set.univ := by
      unfold nativePositionContactAmplitude
      rw [dite_eq_left (show 2 = nativePositionLocalWordLabels.degree 1 l from rfl)]
      simp only [inv_one, one_pow, one_mul, NativePositionTrim.contactAmplitudes,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rfl
    have hWeight : ‖U Set.univ‖ₑ ≤
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂U.variation := by
      refine (U.enorm_measure_le_variation Set.univ).trans ?_
      rw [← lintegral_one]
      exact lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ (R • y)
    have hPrice : a^2 * (Real.sqrt R)^2 * R^(ordinaryJetOrder dirs + 1) / R^2 = a^2 := by
      rw [horder, zero_add, pow_one, Real.sq_sqrt hR.le]
      field_simp
    rw [hRead, hPrice, enorm_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
    exact (mul_le_mul' (nativePositionQuadraticContactSign_enorm_le _ _ _ _) hWeight).trans_eq
      (one_mul _)

end TiltedIsing.Impl.Reference.Packet7R1
