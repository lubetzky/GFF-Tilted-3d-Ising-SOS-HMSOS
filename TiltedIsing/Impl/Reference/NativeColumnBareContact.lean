-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactVariation
import all TiltedIsing.Impl.Reference.PositionContactVariation
import Mathlib.Tactic

/-! # The depth-independent bound for an uncentred marked contact -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The marked Taylor contact extracts only the bare two-field atom.
At its nonzero labels the weighted engineering factor is exactly the
square of the degree weight, independent of the scale. -/
theorem nativePositionMarkedContactAmplitudeT_enorm_le_of_mass
    {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 1 dirs) (T κ R A : ℝ)
    [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (hA : 0 < A)
    (β : Fin f → Bool × Bool) (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (b : NativePositionLocalLabel 1) :
    ‖nativePositionContactAmplitude trim (nativePositionTrimGeometryT T R hR) β 1 U b‖ₑ ≤
      ENNReal.ofReal ((A^2)⁻¹) * nativeJetMass T κ A R R dirs U := by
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
    let G := nativePositionTrimGeometryT T R hR
    let z := nativePositionTrimFirstContact G (.inr (0 : Fin 1)) U
    let W := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation
    have hi : ‖z‖ₑ ≤ W := nativePositionFirstContactT_enorm_le T κ R hR hκ _ U
    have hs : nativeJetMass T κ A R R dirs U = ENNReal.ofReal (A^2) * W := by
      unfold nativeJetMass
      rw [horder, Real.sq_sqrt hR.le, zero_add, pow_one]
      congr 2
      field_simp
    have hread : nativePositionContactAmplitude (.marked rfl hm horder) G β 1 U b =
        nativePositionQuadraticContactSign β b (fun _ => []) (fun _ => []) * z := by
      unfold nativePositionContactAmplitude
      rw [dite_eq_left (show 2 = nativePositionLocalWordLabels.degree 1 b from rfl)]
      simp only [inv_one, one_pow, one_mul, NativePositionTrim.contactAmplitudes,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rfl
    rw [hs, hread, enorm_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have ha : (A^2)⁻¹ * A^2 = 1 := inv_mul_cancel₀ (by positivity)
    rw [ha, ENNReal.ofReal_one, one_mul]
    exact (mul_le_mul' (nativePositionQuadraticContactSign_enorm_le _ _ _ _) hi).trans_eq
      (one_mul _)

/-- The carried part of a marked contact is absolutely bounded by
the incoming field-scaled marked mass. -/
theorem nativePositionMarkedCarryContact_tsum_enorm_le
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (T κ R A : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (hA : 0 < A)
    (U : NativePositionWords labels) (d : ℂ) (b : NativePositionLocalLabel 1) :
    let geometry := nativePositionTrimGeometryT T R hR
    let scaled (l : I 1) := d^(labels.degree 1 l/2) • U 1 l
    (∑' l : I 1, ‖nativePositionContactAmplitude (nativePositionCarryTrim labels l)
      geometry (labels.colors 1 l) 1 (scaled l) b‖ₑ) ≤
      ENNReal.ofReal ((A^2)⁻¹) *
        nativeJetFamilyMass (labels.degree 1) T κ A R R (labels.directions 1) scaled := by
  intro geometry scaled
  rw [nativeJetFamilyMass, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun l =>
    nativePositionMarkedContactAmplitudeT_enorm_le_of_mass (nativePositionCarryTrim labels l)
      T κ R A hR hκ hA (labels.colors 1 l) (scaled l) b

end TiltedIsing.Impl.Reference.Packet7R1
