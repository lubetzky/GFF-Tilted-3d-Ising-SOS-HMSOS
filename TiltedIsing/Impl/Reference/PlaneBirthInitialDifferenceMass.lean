-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthInitialMass
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

/-! # The signed amplitude change at the birth -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At lag zero all marked mass is the pair atom. Its signed change is
the same atom with the difference of the two amplitudes. -/
theorem nativePositionPlaneBirthTrackOn_initialMarkedDifferenceMass
    (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t : ℕ)
    (U V : ∀ j, NativePositionWords (L j).2) (z z' : ℕ → ℂ) (a b : ℂ)
    (κ ρ R : ℝ) (hR : 0 < R) :
    let B := (nativePositionPlaneBirthLabelsOn L χ t 0).2
    let X := nativePositionPlaneBirthTrackOn L D χ t U z a 0
    let Y := nativePositionPlaneBirthTrackOn L D χ t V z' b 0
    nativeJetPlaneFamilyMass (B.degree 1) κ ρ R R (B.directions 1) (X 1 - Y 1) =
      ENNReal.ofReal (ρ^2) * ‖a-b‖ₑ := by
  intro B X Y
  let Z := nativePositionPlaneBirthTrackOn L D χ t U z (a-b) 0
  have hAtom : X 1 - Y 1 = Z 1 := by
    funext l
    change VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) a -
      VectorMeasure.dirac 0 b = VectorMeasure.dirac 0 (a-b)
    apply VectorMeasure.ext
    intro S hS
    rw [VectorMeasure.sub_apply]
    by_cases h : (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) ∈ S
    · simp only [VectorMeasure.dirac_apply_of_mem hS h]
    · simp only [VectorMeasure.dirac_apply_of_notMem h, sub_zero]
  rw [hAtom]
  exact nativePositionPlaneBirthTrackOn_initialMarkedMass L D χ t U z (a-b) κ ρ R hR

/-- The change of the actual birth amplitude is the adjacent step-ratio
change multiplied by the fixed inverse half scale. -/
theorem selectedNativeSourceUnitAtomAmplitude_sub_norm
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (j : ℕ) :
    let D := packet7C3SelectedChart P i
    ‖nativeSourceUnitAtomAmplitude D g (j+1) - nativeSourceUnitAtomAmplitude D g j‖ =
      ‖nativeStepRatio D g (j+1) - nativeStepRatio D g j‖ * (2/s.val) := by
  intro D
  rw [selectedNativeSourceUnitAtomAmplitude_eq P i, selectedNativeSourceUnitAtomAmplitude_eq P i,
    ← sub_mul, nativeDivisor_eq_one_add_stepRatio, nativeDivisor_eq_one_add_stepRatio,
    add_sub_add_left_eq_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (half_pos s.property).le]
  congr 1
  have hs : s.val ≠ 0 := s.property.ne'
  field_simp

end TiltedIsing.Impl.Reference.Packet7R1
