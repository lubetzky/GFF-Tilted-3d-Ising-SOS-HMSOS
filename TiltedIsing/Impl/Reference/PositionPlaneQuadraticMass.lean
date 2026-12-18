-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetMass
import Mathlib.Tactic

/-! # Plane mass of the common quadratic and slope trim branches -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

local notation "Quad" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)

private theorem measurable_quadraticJetPin : Measurable nativeQuadraticJetPin := by
  apply Measurable.of_eval
  rintro (i | i)
  · fin_cases i
    · exact measurable_const
    · exact measurable_id
  · exact Fin.elim0 i

private theorem quadraticJetPin_smul (a : ℝ) (y : ℝ × ℝ) :
    nativeQuadraticJetPin (a • y) = a • nativeQuadraticJetPin y := by
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [nativeQuadraticJetPin]
  · exact Fin.elim0 i

private theorem quadraticJetPin_displacement (x : Quad) :
    nativeQuadraticJetPin (referenceUV_reanchor (.inl 0) x (.inl 1)) =
      referenceUV_reanchor (.inl 0) x := by
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [nativeQuadraticJetPin, referenceUV_reanchor]
  · exact Fin.elim0 i

private theorem planeQuadraticRow_transport_le
    (r κ : ℝ) (hκ : 0 ≤ κ) (k : ℕ) (moment : (ℝ × ℝ) → ℝ)
    (hm : Measurable moment) (U : VectorMeasure Quad ℂ) [IsFiniteMeasure U.variation] :
    (∫⁻ y, referencePlanar_steinerWeight κ ((r/2) • y)
      ∂(nativePositionQuadraticTaylorRowP k moment U).variation) ≤
      ∫⁻ x, ‖moment (referenceUV_reanchor (.inl 0) x (.inl 1))‖ₑ *
        referencePlanar_steinerWeight κ ((r/2) • referenceUV_reanchor (.inl 0) x)
        ∂U.variation := by
  let reanchor : Quad → Quad := referenceUV_reanchor (.inl 0)
  let η := U.map reanchor
  let d (x : Quad) := x (.inl 1)
  let W (x : Quad) := referencePlanar_steinerWeight κ ((r/2) • x)
  let Wpin (y : ℝ × ℝ) := W (nativeQuadraticJetPin y)
  let ν := referencePlanar_p115_taylorJetMeasure k η d (moment ∘ d)
  have hη : η.variation ≤ U.variation.map reanchor := VectorMeasure.variation_map_le
  let : IsFiniteMeasure η.variation := isFiniteMeasure_of_le _ hη
  have hreanchor : Measurable reanchor := referenceUV_reanchor_measurable _
  have hd : Measurable d := measurable_pi_apply _
  have hW : Measurable W :=
    (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul _)
  have hWpin : Measurable Wpin := hW.comp measurable_quadraticJetPin
  have hmono (x : Quad) (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1) :
      Wpin (a • d x) ≤ Wpin (d x) := by
    change W (nativeQuadraticJetPin (a • d x)) ≤ W (nativeQuadraticJetPin (d x))
    rw [quadraticJetPin_smul]
    dsimp only [W]
    rw [smul_comm (r/2) a]
    exact referencePlanar_p115_steinerWeight_smul_le a κ ha.1.le ha.2 hκ _
  change (∫⁻ y, W y ∂(ν.map nativeQuadraticJetPin).variation) ≤ _
  calc
    _ ≤ ∫⁻ y, W y ∂ν.variation.map nativeQuadraticJetPin :=
      lintegral_mono' VectorMeasure.variation_map_le le_rfl
    _ = ∫⁻ y, Wpin y ∂ν.variation := lintegral_map hW measurable_quadraticJetPin
    _ ≤ ∫⁻ x, ‖moment (d x)‖ₑ * Wpin (d x) ∂η.variation :=
      referencePlanar_p115_taylorJetMeasure_weightedVariation_le k η d hd (moment ∘ d)
        (hm.comp hd) Wpin hWpin hmono
    _ ≤ ∫⁻ x, ‖moment (d x)‖ₑ * Wpin (d x) ∂U.variation.map reanchor :=
      lintegral_mono' hη le_rfl
    _ = ∫⁻ x, ‖moment (d (reanchor x))‖ₑ * Wpin (d (reanchor x)) ∂U.variation :=
      lintegral_map ((hm.comp hd).enorm.mul (hWpin.comp hd)) hreanchor
    _ = _ := by
      apply lintegral_congr
      intro x
      change ‖moment (d (reanchor x))‖ₑ * W (nativeQuadraticJetPin (d (reanchor x))) =
        ‖moment (d (reanchor x))‖ₑ * W (reanchor x)
      rw [quadraticJetPin_displacement]

/-- The actual plane quadratic trim pays its moment before the two
pushforwards take variation. One displacement gives the slope branch,
and two give the Hessian branch. -/
theorem nativePositionQuadraticTaylorRowP_weight_le
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ) (k p : ℕ)
    (moment : (ℝ × ℝ) → ℝ) (hm : Measurable moment)
    (hMom : ∀ y, ‖moment y‖ ≤ ‖y‖^p)
    (U : VectorMeasure Quad ℂ) [IsFiniteMeasure U.variation] :
    (∫⁻ y, referencePlanar_steinerWeight κ ((r/2) • y)
      ∂(nativePositionQuadraticTaylorRowP k moment U).variation) ≤
      ENNReal.ofReal (r⁻¹^p * (4 * ((2*p+4).factorial : ℝ) /
        (κ/2)^(2*p+4) * Real.exp (2*κ))) *
        ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂U.variation := by
  let u : Quad → Quad := referenceUV_reanchor (.inl 0)
  let d : Quad → ℝ × ℝ := fun x => u x (.inl 1)
  let W : Quad → ℝ≥0∞ := fun x => referencePlanar_steinerWeight κ (r • x)
  let W' : Quad → ℝ≥0∞ := fun x => referencePlanar_steinerWeight κ ((r/2) • u x)
  let C := ENNReal.ofReal (r⁻¹^p * (4 * ((2*p+4).factorial : ℝ) /
    (κ/2)^(2*p+4) * Real.exp (2*κ)))
  have hWin : Measurable W :=
    (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul r)
  have hPoint (x : Quad) : ‖moment (d x)‖ₑ * W' x ≤ C * W x := by
    have hMoment : ‖moment (d x)‖ₑ ≤ ENNReal.ofReal (‖d x‖^p) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hMom _)
    have hPay : ENNReal.ofReal (‖d x‖^p) * W' x ≤ C * W x :=
      nativePositionPlaneDisplacement_weight_le (I := Fin 2 ⊕ Fin 0)
        r κ hr hκ (.inl 0) (.inl 1) p x
    exact (mul_le_mul' hMoment (le_refl (W' x))).trans hPay
  calc
    _ ≤ ∫⁻ x, ‖moment (d x)‖ₑ * W' x ∂U.variation :=
      planeQuadraticRow_transport_le r κ hκ.le k moment hm U
    _ ≤ ∫⁻ x, C * W x ∂U.variation := lintegral_mono hPoint
    _ = _ := lintegral_const_mul C hWin

end TiltedIsing.Impl.Reference.Packet7R1
