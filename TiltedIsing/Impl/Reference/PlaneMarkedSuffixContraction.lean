-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedDifferenceStep
public import TiltedIsing.Impl.Reference.MarkedBranchDepthSum
import TiltedIsing.Impl.Reference.PositionPlaneTrack
import TiltedIsing.Impl.Reference.PositionPlaneOrdinaryDifferenceStep
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

/-! # Contraction after a chronological replacement in the source column -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem planeSuffix_rate_le :
    (51/100 : ℝ≥0∞) + 1/100 + 1/100 ≤ ENNReal.ofReal (decay (7/8)) := by
  have hBase : (0 : ℝ) ≤ 51/100 + 1/100 + 1/100 := by norm_num
  have hRate := nativeColumnRate_le_decay_sevenEighths (η := 0) (u := 1/100) (b := 1/100)
    (by norm_num) le_rfl le_rfl hBase
  have hRate' : (53/100 : ℝ) ≤ decay (7/8) := by linarith
  have h51 : ENNReal.ofReal (51/100 : ℝ) = (51/100 : ℝ≥0∞) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  have h01 : ENNReal.ofReal (1/100 : ℝ) = (1/100 : ℝ≥0∞) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [← h51, ← h01, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show (51/100 : ℝ) + 1/100 + 1/100 = 53/100 by norm_num]
  exact ENNReal.ofReal_le_ofReal hRate'

/-- On a common ratio history, contract the centered marked difference at
the seven-eighths rate and retain the forcing by the ordinary difference. -/
theorem selectedPositionPlaneMarkedShell_forcedDecay_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/201 →
      ∀ {I C : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C) (U V : NativePositionWords labels)
        (a : ∀ m, C m → ℂ),
      let M (m : Fin 2) := nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m)
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (∀ m, M m (U m) < ⊤) → (∀ m, M m (V m) < ⊤) →
      (∀ l, ¬ NativePositionIrrelevantLabel labels 1 l → U 1 l = V 1 l) →
      let E (m : Fin 2) := ∑' l, max
        (nativePositionPlaneLabelMass κ ρ R (labels.directions m l) (U m l))
        (nativePositionPlaneLabelMass κ ρ R (labels.directions m l) (V m l))
      let T := ENNReal.ofReal (nativePositionPlaneTrimConstant κ)
      ENNReal.ofReal θ * E 0 ≤ 1/2 →
      64 * T * ENNReal.ofReal θ * E 0 ≤ 1/100 →
      let out := nativePositionShellWordLabels labels contacts
      let rows := nativePositionShellRowsP labels contacts D g j
      nativeJetPlaneFamilyMass (out.degree 1) κ ρ (R/2) (R/2) (out.directions 1)
        (rows U a 1 - rows V a 1) ≤
        ENNReal.ofReal (decay (7/8)) * M 1 (U 1 - V 1) +
          256 * T * ENNReal.ofReal θ * E 1 * M 0 (U 0 - V 0) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedPositionPlaneMarkedShell_differenceMass_le P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ ρ hκ hcap hρ hGram hUnary i g j D R hz I C labels contacts U V a M hDirs
    hU hV hRel E T hAct hConnected out rows
  have hR : 0 < R := by dsimp [R]; positivity
  have hIntegral (Y : NativePositionWords labels) (hY : ∀ m, M m (Y m) < ⊤) (m : Fin 2) (l : I m) :=
    nativePositionPlane_integral_lt_top_of_mass labels κ ρ R hρ hR m Y
      (by rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]; exact hY m) l
  have h := hStep i g j (hz.trans (by norm_num))
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz)
    κ hκ hcap ρ hρ hGram labels contacts U V a hDirs (hIntegral U hU) (hIntegral V hV) hRel hAct
  refine h.trans (add_le_add (mul_le_mul' ?_ le_rfl) le_rfl)
  exact (add_le_add (add_le_add le_rfl hUnary) hConnected).trans planeSuffix_rate_le

/-- Once a chronological replacement has been made, translating the marked
difference through a common earlier-calendar shell spends at most the full
seven-eighths rate. The common ordinary words and centered relevant rows
are the inputs to this propagation step. -/
theorem selectedPositionPlaneMarkedShell_contract_of_commonOrdinary
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/201 →
      ∀ {I C : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C) (U V : NativePositionWords labels)
        (a : ∀ m, C m → ℂ),
      let M (m : Fin 2) := nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m)
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (∀ m, M m (U m) < ⊤) → (∀ m, M m (V m) < ⊤) →
      U 0 = V 0 →
      (∀ l, ¬ NativePositionIrrelevantLabel labels 1 l → U 1 l = V 1 l) →
      ENNReal.ofReal θ * M 0 (U 0) ≤ 1/2 →
      64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * M 0 (U 0) ≤ 1/100 →
      let out := nativePositionShellWordLabels labels contacts
      let rows := nativePositionShellRowsP labels contacts D g j
      nativeJetPlaneFamilyMass (out.degree 1) κ ρ (R/2) (R/2) (out.directions 1)
        (rows U a 1 - rows V a 1) ≤
        ENNReal.ofReal (decay (7/8)) * M 1 (U 1 - V 1) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedPositionPlaneMarkedShell_forcedDecay_of_activity P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ ρ hκ hcap hρ hGram hUnary i g j D R hz I C labels contacts U V a M hDirs
    hU hV hOrd hRel hAct hConnected out rows
  let E₀ := ∑' l, max (nativePositionPlaneLabelMass κ ρ R (labels.directions 0 l) (U 0 l))
    (nativePositionPlaneLabelMass κ ρ R (labels.directions 0 l) (V 0 l))
  have hActivity : E₀ = M 0 (U 0) := by
    unfold E₀
    rw [← hOrd]
    simp only [max_self]
    rfl
  have hAct' : ENNReal.ofReal θ * E₀ ≤ 1/2 := hActivity.symm ▸ hAct
  have hConnected' : 64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ *
      E₀ ≤ 1/100 := hActivity.symm ▸ hConnected
  have h := hStep κ ρ hκ hcap hρ hGram hUnary i g j hz labels contacts U V a hDirs hU hV hRel
    hAct' hConnected'
  change _ ≤ _ + _ * M 0 (U 0 - V 0) at h
  rw [← hOrd, sub_self] at h
  have hZero : M 0 0 = 0 := by
    simp [M, nativeJetPlaneFamilyMass, VectorMeasure.variation_zero]
  rw [hZero, mul_zero, add_zero] at h
  exact h

/-- A change of the ordinary words contracts on a common suffix once
both tracks have restored the same relevant contact rows. -/
theorem selectedPositionPlaneOrdinaryShell_contract_of_commonContacts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ {I C : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C) (U V : NativePositionWords labels)
        (a : ∀ m, C m → ℂ),
      let M (m : Fin 2) := nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m)
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (∀ m, M m (U m) < ⊤) → (∀ m, M m (V m) < ⊤) →
      (∀ l, ¬ NativePositionIrrelevantLabel labels 0 l → U 0 l = V 0 l) →
      let E := ∑' l, max
        (nativePositionPlaneLabelMass κ ρ R (labels.directions 0 l) (U 0 l))
        (nativePositionPlaneLabelMass κ ρ R (labels.directions 0 l) (V 0 l))
      ENNReal.ofReal θ * E ≤ 1/2 →
      320 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E ≤ 1/100 →
      let out := nativePositionShellWordLabels labels contacts
      let rows := nativePositionShellRowsP labels contacts D g j
      nativeJetPlaneFamilyMass (out.degree 0) κ ρ (R/2) (R/2) (out.directions 0)
        (rows U a 0 - rows V a 0) ≤
        ENNReal.ofReal (decay (7/8)) * M 0 (U 0 - V 0) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedPositionPlaneOrdinaryShell_differenceMass_le P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ ρ hκ hcap hρ hGram hUnary i g j D R hz hz' I C labels contacts U V a M
    hDirs hU hV hRel E hAct hConnected out rows
  have hR : 0 < R := by dsimp [R]; positivity
  have hIntegral (Y : NativePositionWords labels) (hY : ∀ m, M m (Y m) < ⊤) (m : Fin 2) (l : I m) :=
    nativePositionPlane_integral_lt_top_of_mass labels κ ρ R hρ hR m Y
      (by rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]; exact hY m) l
  have h := hStep i g j (hz.trans (by norm_num))
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) hz')
    κ hκ hcap ρ hρ hGram labels contacts U V a hDirs (hIntegral U hU) (hIntegral V hV) hRel hAct
  exact h.trans (mul_le_mul' ((add_le_add (add_le_add le_rfl hUnary) hConnected).trans planeSuffix_rate_le) le_rfl)

end TiltedIsing.Impl.Reference.Packet7R1
