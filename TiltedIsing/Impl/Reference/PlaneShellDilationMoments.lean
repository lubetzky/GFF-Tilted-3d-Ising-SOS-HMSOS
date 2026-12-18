-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneCarryEngineering
import TiltedIsing.Impl.Reference.PlaneMassMoments
import all TiltedIsing.Impl.Reference.PositionTrimVariation
import Mathlib.Tactic

/-! # Taylor displacement moments in the dyadic plane comparison -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Weighted variation controls the coordinate moments of signed plane
words, including words with a marked occurrence. -/
theorem planeTrimCoordinateMoments_of_scaledSteinerMass
    {f m : ℕ} (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hf : 0 < f) (κ R : ℝ) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hU : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂U.variation) < ⊤) :
    IsFiniteMeasure U.variation ∧
    (∀ (pin : Fin f ⊕ Fin m) (i : Fin f) (a : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) a) U.variation) ∧
    (∀ (pin : Fin f ⊕ Fin m) (i : Fin f) (a c : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) a *
        nativePositionQuadraticComponent (x (.inl i) - x pin) c) U.variation) := by
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, hf⟩⟩
  refine ⟨⟨variation_univ_lt_top_of_scaledSteinerMass κ R hκ U hU⟩, ?_, ?_⟩
  · intro pin i a
    have hDisp : Measurable (fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => x (.inl i) - x pin) :=
      (measurable_pi_apply (Sum.inl i : Fin f ⊕ Fin m)).sub (measurable_pi_apply pin)
    have hm := (quadraticComponent_measurable a).comp hDisp
    refine (integrable_pair_norm_of_scaledSteinerMass κ R hκ hR U hU (.inl i) pin).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    exact quadraticComponent_norm_le (x (.inl i) - x pin) a
  · intro pin i a c
    have hDisp : Measurable (fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => x (.inl i) - x pin) :=
      (measurable_pi_apply (Sum.inl i : Fin f ⊕ Fin m)).sub (measurable_pi_apply pin)
    have hm (d : Fin 2) := (quadraticComponent_measurable d).comp hDisp
    refine (integrable_pair_sq_of_scaledSteinerMass κ R hκ hR U hU (.inl i) pin).mono'
      ((hm a).mul (hm c)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul, pow_two]
    exact mul_le_mul (quadraticComponent_norm_le _ a) (quadraticComponent_norm_le _ c)
      (norm_nonneg _) (norm_nonneg _)

/-- Finite incoming Steiner mass suffices to transport each carried
branch, with its incoming and outgoing field factors. -/
theorem nativePositionShellCoefficients_carry_half_of_weighted
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C) (G G' : NativePositionShellGeometry)
    (incoming outgoing : ℂ) (U : NativePositionWords labels)
    (localRows localRows' : NativePositionWords contacts)
    {m : Fin 2} (i : I m) (b : (nativePositionCarryTrim labels i).Branch)
    (κ R : ℝ) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hU : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U m i).variation) < ⊤) :
    nativePositionPlaneWords_half (nativePositionShellWordLabels labels contacts)
      (nativePositionShellCoefficients labels contacts G' nativePositionTrimGeometryP
        incoming outgoing U localRows') m (.carry i b) =
    nativePositionShellCoefficients labels contacts G nativePositionTrimGeometryP incoming outgoing
      (nativePositionPlaneWords_half labels U) localRows m (.carry i b) := by
  let d := if m = 0 then (1 : ℂ) else incoming⁻¹
  let W := d^(labels.degree m i/2) • U m i
  have hW : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂W.variation) < ⊤ := by
    dsimp only [W]
    rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top (enorm_lt_top) hU
  obtain ⟨hFinite, hLinear, hQuadratic⟩ :=
    planeTrimCoordinateMoments_of_scaledSteinerMass W (labels.positive m i) κ R hκ hR hW
  letI := hFinite
  exact nativePositionShellCoefficients_carry_half_engineering labels contacts G G'
    incoming outgoing U localRows localRows' i b hLinear hQuadratic

end TiltedIsing.Impl.Reference.Packet7R1
