-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthTrackOn
import all TiltedIsing.Impl.Reference.SelectedTerminalScheduleShift
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedMeasure
import Mathlib.Tactic

/-! # The mass and amplitude of an aligned birth atom -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The marked seed has exactly the contact mass in any receiving
units. It is independent of the ordinary words and calendar. -/
theorem nativePositionPlaneBirthTrackOn_initialMarkedMass
    (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t : ℕ)
    (U : ∀ j, NativePositionWords (L j).2) (z : ℕ → ℂ) (a : ℂ) (κ ρ R : ℝ) (hR : 0 < R) :
    let B := (nativePositionPlaneBirthLabelsOn L χ t 0).2
    nativeJetPlaneFamilyMass (B.degree 1) κ ρ R R (B.directions 1)
      (nativePositionPlaneBirthTrackOn L D χ t U z a 0 1) =
        ENNReal.ofReal (ρ^2) * ‖a‖ₑ := by
  intro B
  unfold nativeJetPlaneFamilyMass
  change (∑' _ : PUnit.{1}, ENNReal.ofReal (ρ^2 * (Real.sqrt R)^2 * R^(0+1) / R^2) *
    ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
      ∂(VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) a).variation) = _
  rw [tsum_fintype, Fintype.sum_unique]
  have hMeas : Measurable (fun x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ =>
      referencePlanar_steinerWeight κ (R • x)) :=
    (referencePlanar_steinerWeight_measurable _).comp (measurable_const_smul _)
  rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hMeas, smul_eq_mul,
    smul_zero]
  have hZero : referencePlanar_steinerWeight κ (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) = 1 :=
    steinerWeight_zero_positions κ
  rw [hZero, mul_one, Nat.zero_add, pow_one, Real.sq_sqrt hR.le]
  congr 2
  field_simp

/-- The native unit amplitude in the aligned receiving units is the
current field divisor times the reciprocal of the selected half scale. -/
theorem selectedNativeSourceUnitAtomAmplitude_eq
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (j : ℕ) :
    let D := packet7C3SelectedChart P i
    nativeSourceUnitAtomAmplitude D g j =
      nativeDivisor D g j * ((s.val/2 : ℝ) : ℂ)⁻¹ := by
  intro D
  have h := congrArg Inv.inv (selectedCoincidenceUnit_inv P i)
  simp only [inv_inv] at h
  unfold nativeSourceUnitAtomAmplitude
  rw [mul_assoc, h]

/-- The marked seed mass budget can be chosen before the selected chart
and before the birth depth. -/
theorem selectedNativeSourceUnitAtomAmplitude_norm_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/201) :
    ‖nativeSourceUnitAtomAmplitude (packet7C3SelectedChart P i) g j‖ ≤ 4/s.val := by
  rw [selectedNativeSourceUnitAtomAmplitude_eq P i, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (half_pos s.property).le]
  have h : ‖nativeDivisor (packet7C3SelectedChart P i) g j‖ ≤ 2 := by
    rw [nativeDivisor_eq_one_add_stepRatio]
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  calc
    _ ≤ 2 * (s.val/2)⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (half_pos s.property).le)
    _ = _ := by field_simp <;> ring

end TiltedIsing.Impl.Reference.Packet7R1
