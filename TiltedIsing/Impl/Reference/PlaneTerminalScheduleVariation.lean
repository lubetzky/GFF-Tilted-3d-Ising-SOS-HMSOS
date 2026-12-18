-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTerminalPrescribedMass
public import TiltedIsing.Impl.Reference.PlaneTerminalFieldVariation
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import Mathlib.Tactic

/-! # Joint covariance and incoming field variation on a single terminal shell -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem terminal_converted_mass_le
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (κ ρ R : ℝ) (hρ : 0 ≤ ρ) (hR : 0 < R)
    (x : ℂ) (hx : ‖x⁻¹‖ ≤ ((24/25 : ℝ)^2)⁻¹) (U : NativePositionWords labels) :
    nativeJetPlaneFamilyMass (labels.degree 1) κ ((24/25)*ρ) R R (labels.directions 1)
      (fun l => x⁻¹^(labels.degree 1 l/2) • U 1 l) ≤
      nativeJetPlaneFamilyMass (labels.degree 1) κ ρ R R (labels.directions 1) (U 1) := by
  have hs := Real.sqrt_le_sqrt hx
  rw [Real.sqrt_inv, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 24/25)] at hs
  have h : (24/25)*ρ * Real.sqrt ‖x⁻¹‖ ≤ ρ :=
    (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
  exact nativePositionPlane_smul_familyMass_le labels 1 κ _ ρ R (by positivity) hR x⁻¹ h U

/-- The terminal mark from changing both prescribed shell entries on
the same words is the sum of the covariance and field-conversion prices.
Both prices use the marked mass at the original degree width. -/
theorem selectedPositionPlaneMarkedContactRow_scheduleDifference_enorm_tsum_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z z' x y : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖z'‖ ≤ 1/4 →
      x ≠ 0 → y ≠ 0 → ‖x⁻¹‖ ≤ 201/200 → ‖y⁻¹‖ ≤ 201/200 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (ρ : ℝ), 0 < ρ → 20*Real.sqrt Γ ≤ ρ →
        (∀ m l k, (labels.directions m l k).length ≤ 2) →
        (∀ m l, (∫⁻ p, referencePlanar_steinerWeight κ (R • p) ∂(U m l).variation) < ⊤) →
        let A := 24/25*ρ
        let a := A/2
        let E := nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (U 0)
        let M := nativeJetPlaneFamilyMass (labels.degree 1) κ ρ R R (labels.directions 1) (U 1)
        ENNReal.ofReal θ * E ≤ 1/2 →
        ∀ l : NativePositionLocalLabel 1,
        let row z x := nativePositionPlaneMarkedContactRow labels
          (nativePositionShellGeometryPAtRatio D j z) x U l
        (∑' τ, ‖row z x τ - row z' y τ‖ₑ) ≤
          ((60*‖z-z'‖ₑ) + (3213*‖x-y‖ₑ)) * ENNReal.ofReal ((a^2)⁻¹) * M := by
  obtain ⟨θa, Γa, κa, hθa, hΓa, hκa, hAbs⟩ :=
    selectedPositionPlaneMarkedContactRow_enorm_tsum_le_of_prescribedActivity P
  obtain ⟨θd, Γd, κd, hθd, hΓd, hκd, hDiff⟩ :=
    selectedPositionPlaneMarkedContactRow_ratioDifference_enorm_tsum_le P
  refine ⟨max θa θd, max Γa Γd, min κa κd, hθa.trans_le (le_max_left ..),
    hΓa.trans (le_max_left ..), lt_min hκa hκd, ?_⟩
  intro i g j z z' x y D R hg hz hz' hx hy hIx hIy κ hκ hcap I labels U ρ hρ hWidth hDirs hWin
    A a E M hSmall l row
  let u := (24/25 : ℂ)^2
  let C := ENNReal.ofReal ((a^2)⁻¹)
  have hA : 0 < A := by dsimp [A]; positivity
  have ha : 0 < a := half_pos hA
  have hReserve : a + A/4 ≤ A := by dsimp [a]; linarith
  have hGram (Γ : ℝ) (hΓ : Γ ≤ max Γa Γd) : Γ ≤ (A/4)^2 := by
    have hRoot := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓ)
      (by norm_num : (0 : ℝ) ≤ 20)).trans hWidth
    have hN : Real.sqrt Γ ≤ A/4 := by
      dsimp [A]; linarith [Real.sqrt_nonneg Γ]
    calc
      Γ ≤ (Real.sqrt Γ)^2 := by
        rcases le_or_gt 0 Γ with h | h
        · rw [Real.sq_sqrt h]
        · exact h.le.trans (sq_nonneg _)
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hN _
  have hRes (Γ : ℝ) (hΓ : Γ ≤ max Γa Γd) : a + 4*Real.sqrt Γ ≤ A := by
    have hRoot := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓ)
      (by norm_num : (0 : ℝ) ≤ 20)).trans hWidth
    dsimp [a, A]
    linarith [Real.sqrt_nonneg Γ]
  have hAct (θ : ℝ) (hθ : θ ≤ max θa θd) : ENNReal.ofReal θ * E ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hθ) le_rfl).trans hSmall
  have hMass (v : ℂ) (hv : ‖v⁻¹‖ ≤ ((24/25 : ℝ)^2)⁻¹) :
      nativeJetPlaneFamilyMass (labels.degree 1) κ A R R (labels.directions 1)
        (fun l => v⁻¹^(labels.degree 1 l/2) • U 1 l) ≤ M :=
    terminal_converted_mass_le labels κ ρ R hρ.le (by dsimp [R]; positivity) v hv U
  have hu : ‖u⁻¹‖ ≤ ((24/25 : ℝ)^2)⁻¹ := by norm_num [u, norm_inv, norm_pow]
  have hX := hMass x (hIx.trans (by norm_num))
  have hAbsU : (∑' τ, ‖row z' u τ‖ₑ) ≤ 63*C*M :=
    (hAbs i g j z' hg hz' κ hκ (hcap.trans (min_le_left ..)) labels U u a A ha hA hReserve
      (hGram Γa (le_max_left ..)) (hRes Γa (le_max_left ..)) hDirs hWin
      (hAct θa (le_max_left ..)) l).trans (mul_le_mul' le_rfl (hMass u hu))
  have hCov : (∑' τ, ‖row z x τ - row z' x τ‖ₑ) ≤ 60*C*‖z-z'‖ₑ*M :=
    (hDiff i g j z z' hg hz hz' κ hκ (hcap.trans (min_le_right ..)) labels U x a A ha hA hReserve
      (hGram Γd (le_max_right ..)) (hRes Γd (le_max_right ..)) hDirs hWin
      (hAct θd (le_max_right ..)) l).trans (mul_le_mul' le_rfl hX)
  have hDiv : (∑' τ, ‖row z' x τ - row z' y τ‖ₑ) ≤ ENNReal.ofReal (51*‖x-y‖) * (63*C*M) :=
    (nativePositionPlaneMarkedContactRow_incoming_difference_enorm_tsum_le labels
      (nativePositionShellGeometryPAtRatio D j z') U l x y hx hy hIx hIy).trans
      (mul_le_mul' le_rfl hAbsU)
  calc
    _ ≤ ∑' τ, (‖row z x τ - row z' x τ‖ₑ + ‖row z' x τ - row z' y τ‖ₑ) := by
      apply ENNReal.tsum_le_tsum
      intro τ
      exact (congrArg (fun v : ℂ => ‖v‖ₑ) (sub_add_sub_cancel (row z x τ) (row z' x τ) (row z' y τ))).symm.le.trans
        (enorm_add_le _ _)
    _ ≤ 60*C*‖z-z'‖ₑ*M + ENNReal.ofReal (51*‖x-y‖) * (63*C*M) := by
      rw [ENNReal.tsum_add]
      exact add_le_add hCov hDiv
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 51), ENNReal.ofReal_ofNat, ofReal_norm]
      have hN : (51 : ℝ≥0∞)*63 = 3213 := by norm_num
      rw [add_mul, add_mul, show (51 : ℝ≥0∞) * ‖x-y‖ₑ * (63*C*M) =
          (51*63)*‖x-y‖ₑ*C*M by ac_rfl, hN]
      ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
