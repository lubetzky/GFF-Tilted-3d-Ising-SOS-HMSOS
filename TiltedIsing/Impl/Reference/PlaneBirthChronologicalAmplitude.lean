-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthChronologicalInjection
public import TiltedIsing.Impl.Reference.PlaneBirthAmplitudeInjection
import TiltedIsing.Impl.Reference.SelectedShortLagRatioShift
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import TiltedIsing.Impl.Reference.PositionPlaneShellRatio
import Mathlib.Tactic

/-! # The chronological replacement at the birth shell -/

public section

open Metric
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At the birth shell both the entry and the actual birth amplitude
change. Splitting through the old entry with the new amplitude pays
both differences at the same half-rate. -/
theorem selectedPositionPlaneBirthChronological_initialInjection_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d θ Γ cap : ℝ, 0 < d ∧ 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
      ∀ κ A : ℝ, 0 < κ → κ ≤ cap → 0 < A →
      let ρ := (24/25 : ℝ)^2*A
      16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
      ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ i w χ (g : ℂ) (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
        (seed : NativePositionWords base.2) (t : ℕ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let e h k := if k < h then k+1 else k
      let L := nativePositionTrackLabels base
      let U h := nativePositionPlanePrescribedTrack base D 0 seed
        (fun k => (nativeStepRatio D g (e h k), nativeDivisor D g (e h k+1),
          nativePositionPrescribedContacts D g w (e h k+1)))
      let z h k := nativeStepRatio D g (e h k)
      let Z h a := nativePositionPlaneBirthTrackOn L D χ t (U h) (z h) a
      let a := nativeSourceUnitAtomAmplitude D g
      let B k := (nativePositionPlaneBirthLabelsOn L χ t k).2
      let R (k : ℕ) := ((2 : ℝ)^(t+k))⁻¹
      let M (k : ℕ) (m : Fin 2) (width : ℝ) :=
        nativeJetPlaneFamilyMass (m := m.val) ((B k).degree m) κ width (R k) (R k) ((B k).directions m)
      (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) →
      (∀ m l k, ((B 0).directions m l k).length ≤ 2) →
      M 0 0 A (Z t (a t) 0 0) < ⊤ →
      ENNReal.ofReal θ * M 0 0 A (Z t (a t) 0 0) ≤ 1/2 →
      64*ENNReal.ofReal (nativePositionPlaneTrimConstant κ)*ENNReal.ofReal θ * M 0 0 A (Z t (a t) 0 0) ≤ 1/100 →
      M 1 1 ρ (Z (t+1) (a (t+1)) 1 1 - Z t (a t) 1 1) ≤
        K * ENNReal.ofReal (‖g‖*decay (1/2)^t) := by
  obtain ⟨S₁, hS₁, hEntry⟩ :=
    selectedPositionPlaneBirthChronological_markedInjection_le_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hRate⟩ := selectedNativeShortLagRatioShift_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs
  obtain ⟨de, C, θe, Γe, capE, hde, hC, hθe, hΓe, hCapE, hFixed⟩ := hEntry P (hs.trans (min_le_left ..))
  obtain ⟨dr, H, hdr, hH, hRatio⟩ := hRate P (hs.trans (min_le_right ..))
  obtain ⟨θa, Γa, capA, _, _, hCapA, hAmp⟩ :=
    selectedPositionPlaneBirthTrackOn_firstMarkedDifference_le_of_amplitude P
  let θ := max θe θa
  let Γ := max Γe Γa
  refine ⟨min de dr, θ, Γ, min capE capA, lt_min hde hdr, hθe.trans_le (le_max_left ..),
    le_trans hΓe (le_max_left ..), lt_min hCapE hCapA, ?_⟩
  intro κ A hκ hCap hA ρ hWidth hUnary
  let T := ENNReal.ofReal (nativePositionPlaneTrimConstant κ)
  let X (width : ℝ) := ENNReal.ofReal (512*Γe/width^2*nativePositionPlaneTrimConstant κ)
  let F := 8*X (24/25*A) + 832*T + 51*((3/5 : ℝ≥0∞)+X (24/25*ρ)+96*T)
  let F' := (3/5 : ℝ≥0∞) + 1/100 + 1/100 + 32*T
  let Uₑ := ENNReal.ofReal (A^2*(4/s.val))
  let Vₑ := ENNReal.ofReal (ρ^2*(H*(2/s.val)))
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρA : ρ ≤ A := by dsimp only [ρ]; nlinarith
  have hW (G : ℝ) (hG : G ≤ Γ) : 16*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hWidth
  have hT : 0 ≤ nativePositionPlaneTrimConstant κ := nativePositionPlaneTrimConstant_nonneg κ
  have hUnaryA : ENNReal.ofReal (512*Γa/(24/25*ρ)^2*nativePositionPlaneTrimConstant κ) ≤ 1/100 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hUnary
    gcongr
    exact le_max_right ..
  refine ⟨F*(ENNReal.ofReal C*Uₑ)+F'*Vₑ, ?_, ?_⟩
  · dsimp only [F, F', T, X, Uₑ, Vₑ]
    finiteness
  intro i w χ g base seed t hg D e L U z Z a B R M hz hDirs hFin hAct hSmall
  have hs₀ : 0 < s.val := s.property
  have hR : 0 < R 0 := by dsimp [R]; positivity
  have hShift : ‖a (t+1) - a t‖ₑ ≤ ENNReal.ofReal ((H*(2/s.val))* (‖g‖*decay (1/2)^t)) := by
    rw [← ofReal_norm, selectedNativeSourceUnitAtomAmplitude_sub_norm P i g t]
    have h := (hRatio i t g (mem_ball_zero_iff.mpr (hg.trans_le (min_le_right ..)))).1
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))
  have hM₀ (v : ℂ) : Z t v 0 0 = Z t (a t) 0 0 := rfl
  have hM₁ (width : ℝ) (v : ℂ) : M 0 1 width (Z t v 0 1) = ENNReal.ofReal (width^2)*‖v‖ₑ :=
    nativePositionPlaneBirthTrackOn_initialMarkedMass L D χ t (U t) (z t) v κ width (R 0) hR
  have hFin₀ (v : ℂ) : ∀ m, M 0 m A (Z t v 0 m) < ⊤ := by
    intro m
    fin_cases m
    · change M 0 0 A (Z t v 0 0) < ⊤
      rw [hM₀]
      exact hFin
    · change M 0 1 A (Z t v 0 1) < ⊤
      rw [hM₁]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top
  have hMono (v : ℂ) (m : Fin 2) : M 0 m ρ (Z t v 0 m) ≤ M 0 m A (Z t v 0 m) := by
    have h := nativePositionPlane_smul_familyMass_le (B 0) m κ ρ A (R 0) hρ.le hR 1
      (by simpa only [norm_one, Real.sqrt_one, mul_one] using hρA) (Z t v 0)
    simpa only [M, nativeJetPlaneFamilyMass, one_pow, one_smul] using h
  let E := ENNReal.ofReal (‖g‖*decay (1/2)^t)
  have hFixed' := hFixed κ A hκ (hCap.trans (min_le_left ..)) hA (hW _ (le_max_left ..))
    i w χ g base seed t 0 (a (t+1)) (hg.trans_le (min_le_left ..)) hz hDirs (hFin₀ _)
    (by
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left θe θa)) le_rfl).trans ?_
      change ENNReal.ofReal θ * M 0 0 A (Z t (a (t+1)) 0 0) ≤ _
      rw [hM₀]
      exact hAct)
  have hFirst : M 1 1 ρ (Z (t+1) (a (t+1)) 1 1 - Z t (a (t+1)) 1 1) ≤ F*(ENNReal.ofReal C*Uₑ)*E := by
    change _ ≤ F * (ENNReal.ofReal (C*‖g‖*decay (1/2)^t) * M 0 1 A (Z t (a (t+1)) 0 1)) at hFixed'
    refine hFixed'.trans ?_
    have hA' := selectedNativeSourceUnitAtomAmplitude_norm_le P i g (t+1) (hz (t+1))
    have hU : M 0 1 A (Z t (a (t+1)) 0 1) ≤ Uₑ := by
      dsimp only [Uₑ]
      rw [hM₁, ← ofReal_norm, ENNReal.ofReal_mul (sq_nonneg A)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hA')
    rw [mul_assoc C, ENNReal.ofReal_mul hC.le]
    calc
      _ ≤ F * ((ENNReal.ofReal C*E)*Uₑ) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hU)
      _ = _ := by ac_rfl
  have hz₀ : z t t = nativeStepRatio D g t := by simp [z, e]
  have hθa : ENNReal.ofReal θa ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (le_max_right ..)
  have hSecond : M 1 1 ρ (Z t (a (t+1)) 1 1 - Z t (a t) 1 1) ≤ F'*Vₑ*E := by
    refine (hAmp κ ρ hκ (hCap.trans (min_le_right ..)) hρ (hW _ (le_max_right ..)) hUnaryA
      i g L χ t (U t) (z t) (a (t+1)) (a t) hz₀ (hz t) hDirs
      (fun m => ⟨(hMono _ m).trans_lt (hFin₀ _ m), (hMono _ m).trans_lt (hFin₀ _ m)⟩)
      ?_ ?_).trans ?_
    · exact (mul_le_mul' hθa ((hMono _ 0).trans_eq (congrArg (M 0 0 A) (hM₀ _)))).trans hAct
    · exact (mul_le_mul' (mul_le_mul' le_rfl hθa)
        ((hMono _ 0).trans_eq (congrArg (M 0 0 A) (hM₀ _)))).trans hSmall
    · have hPrice : ENNReal.ofReal ((H*(2/s.val))*(‖g‖*decay (1/2)^t)) =
          ENNReal.ofReal (H*(2/s.val))*E := ENNReal.ofReal_mul (by positivity)
      rw [hPrice] at hShift
      dsimp only [Vₑ]
      rw [ENNReal.ofReal_mul (sq_nonneg ρ)]
      calc
        _ ≤ F' * (ENNReal.ofReal (ρ^2)*(ENNReal.ofReal (H*(2/s.val))*E)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hShift)
        _ = _ := by ac_rfl
  refine (nativeJetPlaneFamilyMass_sub_le ((B 1).degree 1) κ ρ (R 1) (R 1) ((B 1).directions 1)
    (Z (t+1) (a (t+1)) 1 1) (Z t (a (t+1)) 1 1) (Z t (a t) 1 1)).trans ?_
  rw [add_mul]
  exact add_le_add hFirst hSecond

end TiltedIsing.Impl.Reference.Packet7R1
