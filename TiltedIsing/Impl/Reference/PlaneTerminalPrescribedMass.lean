-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTerminalRatioVariation
public import TiltedIsing.Impl.Reference.PlaneMarkedContactMassBound
import Mathlib.Tactic

/-! # Terminal absolute row mass at a prescribed covariance and divisor -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The terminal row mass on a prescribed shell is controlled by the
marked incoming mass after the supplied field conversion. -/
theorem selectedPositionPlaneMarkedContactRow_enorm_tsum_le_of_prescribedActivity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (incoming : ℂ) (a A : ℝ), 0 < a → 0 < A →
        a + A/4 ≤ A → Γ ≤ (A/4)^2 → a + 4*Real.sqrt Γ ≤ A →
        (∀ m l k, (labels.directions m l k).length ≤ 2) →
        (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
        let E := nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (U 0)
        let M := nativeJetPlaneFamilyMass (labels.degree 1) κ A R R (labels.directions 1)
          (fun l => incoming⁻¹^(labels.degree 1 l/2) • U 1 l)
        ENNReal.ofReal θ * E ≤ 1/2 →
        ∀ l : NativePositionLocalLabel 1,
        (∑' τ, ‖nativePositionPlaneMarkedContactRow labels
          (nativePositionShellGeometryPAtRatio D j z) incoming U l τ‖ₑ) ≤
          63 * ENNReal.ofReal ((a^2)⁻¹) * M := by
  obtain ⟨θa, Γa, κa, hθa, hΓa, hκa, hAbs⟩ :=
    selectedPositionPlaneMarkedContactRow_enorm_tsum_le_of_activity_atDivisor P
  obtain ⟨θd, Γd, κd, hθd, hΓd, hκd, hDiff⟩ :=
    selectedPositionPlaneMarkedContactRow_ratioDifference_enorm_tsum_le P
  refine ⟨max θa θd, max Γa Γd, min κa κd, hθa.trans_le (le_max_left ..),
    hΓa.trans (le_max_left ..), lt_min hκa hκd, ?_⟩
  intro i g j z D R hg hz κ hκ hcap I labels U incoming a A ha hA hReserve hGram hReserveC hDirs hWin
    E M hSmall l
  let z₀ := nativeStepRatio D g j
  let C := ENNReal.ofReal ((a^2)⁻¹)
  let row (x : ℂ) := nativePositionPlaneMarkedContactRow labels
    (nativePositionShellGeometryPAtRatio D j x) incoming U l
  have hRes (Γ : ℝ) (hΓ : Γ ≤ max Γa Γd) : a + 4*Real.sqrt Γ ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓ)
      (by norm_num : (0 : ℝ) ≤ 4))).trans hReserveC
  have hAct (θ : ℝ) (hθ : θ ≤ max θa θd) : ENNReal.ofReal θ * E ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hθ) le_rfl).trans hSmall
  have hOld : (∑' τ, ‖row z₀ τ‖ₑ) ≤ 3*C*M :=
    hAbs i g j (hg.trans (by norm_num)) κ hκ (hcap.trans (min_le_left ..)) labels U incoming a A
      ha hA hReserve ((le_max_left ..).trans hGram) (hRes Γa (le_max_left ..)) hDirs hWin
      (hAct θa (le_max_left ..)) l
  have hChange : (∑' τ, ‖row z τ - row z₀ τ‖ₑ) ≤ 60*C*‖z-z₀‖ₑ*M :=
    hDiff i g j z z₀ hg hz hg κ hκ (hcap.trans (min_le_right ..)) labels U incoming a A
      ha hA hReserve ((le_max_right ..).trans hGram) (hRes Γd (le_max_right ..)) hDirs hWin
      (hAct θd (le_max_right ..)) l
  have hNorm : ‖z-z₀‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h₀ : ‖z₀‖ ≤ 1/4 := hg
    exact (norm_sub_le _ _).trans (by linarith)
  calc
    _ ≤ ∑' τ, (‖row z τ - row z₀ τ‖ₑ + ‖row z₀ τ‖ₑ) := by
      apply ENNReal.tsum_le_tsum
      intro τ
      exact (congrArg (fun v : ℂ => ‖v‖ₑ) (sub_add_cancel (row z τ) (row z₀ τ))).symm.le.trans
        (enorm_add_le _ _)
    _ ≤ 60*C*M + 3*C*M := by
      rw [ENNReal.tsum_add]
      exact add_le_add (hChange.trans ((mul_le_mul' (mul_le_mul' le_rfl hNorm) le_rfl).trans_eq
        (by rw [mul_one]))) hOld
    _ = _ := by rw [← add_mul, ← add_mul]; norm_num [C]

end TiltedIsing.Impl.Reference.Packet7R1
