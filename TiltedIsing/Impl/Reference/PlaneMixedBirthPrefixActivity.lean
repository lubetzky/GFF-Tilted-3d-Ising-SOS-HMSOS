-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMixedBirthMass
import TiltedIsing.Impl.Reference.PlaneAllMixedBirthMass
import TiltedIsing.Impl.Reference.PlaneBirthInitialMass
import TiltedIsing.Impl.Reference.PlaneBirthPathMass
import TiltedIsing.Impl.Reference.PlaneCommonBirthTelescope
import TiltedIsing.Impl.Reference.Geometric
import Mathlib.Tactic

/-! # A single source-path estimate for all chronological cuts -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On the common aligned grading the marked birth column has the same
source-path envelope at every cut, using the shifted estimate up to the
cut when it follows the birth. The initial mass is the exact atom mass. -/
theorem selectedPositionPlaneMixedBirth_markedMass_le_of_prefixActivity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (seed : NativePositionWords base.2) (w : ℤˣ) (χ : Bool) (t h : ℕ) (a : ℂ),
      let D := packet7C3SelectedChart P i
      let entry (k : ℕ) := (nativeStepRatio D g k, nativeDivisor D g (k+1),
        nativePositionPrescribedContacts D g w (k+1))
      let mixed (k : ℕ) := if k < h then entry (k+1) else entry k
      let L := nativePositionTrackLabels base
      let Y := nativePositionPlaneBirthTrackOn L D χ t
        (nativePositionPlanePrescribedTrack base D 0 seed mixed) (fun k => (mixed k).1) a
      let Z := nativePositionPlaneBirthTrackOn L D χ t
        (nativePositionPlanePrescribedTrack base D 0 seed (fun k => entry (k+1)))
        (fun k => nativeStepRatio D g (k+1)) a
      let B := nativePositionPlaneBirthLabelsOn L χ t
      let R (k : ℕ) := ((2 : ℝ)^(t+k))⁻¹
      let mass (k : ℕ) (q : Fin 2) :=
        nativeJetPlaneFamilyMass ((B k).2.degree q) κ ρ (R k) (R k) ((B k).2.directions q)
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) →
      (∀ k q l p, ((B k).2.directions q l p).length ≤ 2) →
      (∀ k, mass k 0 (Y k 0) < ⊤ ∧ ENNReal.ofReal θ * mass k 0 (Y k 0) ≤ 1/2 ∧
        64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ *
          mass k 0 (Y k 0) ≤ 1/100) →
      let M := ENNReal.ofReal (ρ^2) * ‖a‖ₑ
      (t < h → ∀ k ≤ h-t, mass k 1 (Z k 1) ≤ ENNReal.ofReal (decay (1/8))^k * M) →
      ∀ n, mass n 1 (Y n 1) ≤ ENNReal.ofReal (decay (1/8))^n * M := by

  obtain ⟨θ₁, Γ₁, cap₁, hθ₁, hΓ₁, hcap₁, hMixed⟩ :=
    selectedPositionPlaneMixedBirth_markedMass_le_of_shiftedSourcePath P
  obtain ⟨θ₂, Γ₂, cap₂, hθ₂, hΓ₂, hcap₂, hNative⟩ :=
    selectedPositionPlaneBirthTrackOn_markedMass_le_sourcePath_of_activity P
  let Γ := max Γ₁ Γ₂
  let θ := max θ₁ θ₂
  refine ⟨θ, Γ, min cap₁ cap₂, hθ₁.trans_le (le_max_left ..), hΓ₁.trans (le_max_left ..),
    lt_min hcap₁ hcap₂, ?_⟩
  intro κ ρ hκ hcap hρ hGram hUnary i g base seed w χ t h a D entry mixed L Y Z B R mass
    hz hDirs hAct M hShift n
  have hGram' (G : ℝ) (hG : G ≤ Γ) : 16*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hGram
  have hUnary' (G : ℝ) (hG : G ≤ Γ) :
      ENNReal.ofReal (512*G/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hUnary
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num)) (sq_nonneg _))
      (nativePositionPlaneTrimConstant_nonneg κ)
  have hAct' (c : ℝ) (hc : c ≤ θ) (k : ℕ) :
      mass k 0 (Y k 0) < ⊤ ∧ ENNReal.ofReal c * mass k 0 (Y k 0) ≤ 1/2 ∧
        64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal c *
          mass k 0 (Y k 0) ≤ 1/100 := by
    obtain ⟨hFin, hSmall, hConn⟩ := hAct k
    have h := ENNReal.ofReal_le_ofReal hc
    exact ⟨hFin, (mul_le_mul' h le_rfl).trans hSmall,
      (mul_le_mul' (mul_le_mul' le_rfl h) le_rfl).trans hConn⟩
  by_cases ht : t < h
  · exact hMixed κ ρ hκ (hcap.trans (min_le_left ..)) hρ (hGram' Γ₁ (le_max_left ..))
      (hUnary' Γ₁ (le_max_left ..)) i g base seed w χ t h a ht hz hDirs
      (hAct' θ₁ (le_max_left ..)) M (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)
      (hShift ht) n
  · let U := nativePositionPlanePrescribedTrack base D 0 seed mixed
    let X := nativePositionPlaneBirthTrackOn L D χ t U (nativeStepRatio D g) a
    have hSchedule : (fun j => (mixed j).1) =
        fun j => if j < h then nativeStepRatio D g (j+1) else nativeStepRatio D g j := by
      funext j
      dsimp only [mixed]
      split <;> rfl
    have hX (k : ℕ) : Y k = X k := by
      dsimp only [Y, X]
      rw [hSchedule]
      exact nativePositionPlaneMixedBirth_eq_nativeRatio_of_cut_le_birth L D g χ t h k
        (Nat.le_of_not_gt ht) U (fun j => nativeStepRatio D g (j+1)) a
    have hXAct (k : ℕ) : mass k 0 (X k 0) < ⊤ ∧
        ENNReal.ofReal θ₂ * mass k 0 (X k 0) ≤ 1/2 ∧
        64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ₂ *
          mass k 0 (X k 0) ≤ 1/100 := by
      rw [← hX k]
      exact hAct' θ₂ (le_max_right ..) k
    have h := hNative κ ρ hκ (hcap.trans (min_le_right ..)) hρ (hGram' Γ₂ (le_max_right ..))
      (hUnary' Γ₂ (le_max_right ..)) i g L χ t n U a (fun k _ => hz (t+k))
      (fun k _ => hDirs k) (fun k _ => hXAct k)
    have hStart : mass 0 1 (X 0 1) = M :=
      nativePositionPlaneBirthTrackOn_initialMarkedMass L D χ t U (nativeStepRatio D g) a κ ρ
        (R 0) (by dsimp [R]; positivity)
    rw [hX n]
    exact h.trans_eq (congrArg _ hStart)

end TiltedIsing.Impl.Reference.Packet7R1
