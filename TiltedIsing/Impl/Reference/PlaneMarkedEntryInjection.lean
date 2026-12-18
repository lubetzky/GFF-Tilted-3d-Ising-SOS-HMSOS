-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.GMT17Proposition10
public import TiltedIsing.Impl.Reference.PlaneMarkedFieldInjection
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
import TiltedIsing.Impl.Reference.PlaneShellRatioInjection
import TiltedIsing.Impl.Reference.SelectedShortLagRatioShift
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import TiltedIsing.Impl.Reference.PositionPlaneShellRatio

/-! # The marked injection of one chronological shell replacement -/

public section

open MeasureTheory Metric
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At fixed incoming words, the marked shell change keeps the half-rate
of the adjacent history entries. Both the covariance change and the
incoming field conversion are included. -/
theorem selectedPositionPlaneMarkedEntry_injection_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d C θ Γ cap : ℝ, 0 < d ∧ 0 < C ∧ 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
      ∀ i j (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let z := nativeStepRatio D g
      let v := nativeDivisor D g
      ‖z j‖ ≤ 1/201 → ‖z (j+1)‖ ≤ 1/201 →
      ∀ κ A : ℝ, 0 < κ → κ ≤ cap → 0 < A →
      let A' := (24/25 : ℝ)*A
      let ρ := (24/25 : ℝ)^2*A
      16*Real.sqrt Γ ≤ ρ →
      ∀ {I C₀ : Fin 2 → Type} (L : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C₀) (U : NativePositionWords L) (a : ∀ m, C₀ m → ℂ),
      (∀ m l k, (L.directions m l k).length ≤ 2) →
      (∀ m l, (∫⁻ p, referencePlanar_steinerWeight κ (R • p) ∂(U m l).variation) < ⊤) →
      let M (m : Fin 2) := nativeJetPlaneFamilyMass (L.degree m) κ A R R (L.directions m) (U m)
      ENNReal.ofReal θ * M 0 ≤ 1/2 →
      let T := ENNReal.ofReal (nativePositionPlaneTrimConstant κ)
      let B := nativePositionShellWordLabels L contacts
      let row k := nativePositionShellCoefficients L contacts (nativePositionShellGeometryPAtRatio D j (z k))
        nativePositionTrimGeometryP (v k) (v (j+1)) U (nativePositionContactAtoms contacts a)
      let X width := ENNReal.ofReal (512*Γ/width^2 * nativePositionPlaneTrimConstant κ)
      nativeJetPlaneFamilyMass (B.degree 1) κ ρ (R/2) (R/2) (B.directions 1) (row (j+1) 1 - row j 1) ≤
        (8*X A' + 832*T + 51*((3/5 : ℝ≥0∞)+X (24/25*ρ)+96*T)) *
          (ENNReal.ofReal (C*‖g‖*decay (1/2)^j) * M 1) := by
  obtain ⟨S, hS, hShift⟩ := selectedNativeShortLagRatioShift_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨d, C, hd, hC, hChange⟩ := hShift P hs
  obtain ⟨θ₁, Γ₁, cap₁, hθ₁, hΓ₁, hcap₁, hCov⟩ := selectedPositionPlaneShell_ratioInjection_le_of_activity P
  obtain ⟨θ₂, Γ₂, cap₂, hθ₂, hΓ₂, hcap₂, hField⟩ := selectedPositionPlaneMarkedShell_divisorInjection_le P
  let Γ := max Γ₁ Γ₂
  let θ := max θ₁ θ₂
  refine ⟨d, C, θ, Γ, min cap₁ cap₂, hd, hC, hθ₁.trans_le (le_max_left ..),
    hΓ₁.trans (le_max_left ..), lt_min hcap₁ hcap₂, ?_⟩
  intro i j g hg D R z v hz hz' κ A hκ hcap hA A' ρ hGram I C₀ L contacts U a hDirs hU M hAct T B row X
  have hR : 0 < R := by dsimp [R]; positivity
  have hA' : 0 < A' := by dsimp [A']; positivity
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρA' : ρ = (24/25 : ℝ)*A' := by dsimp [ρ, A']; ring
  have hρA : ρ ≤ A := by dsimp [ρ]; nlinarith
  have hGram' (G : ℝ) (hG : G ≤ Γ) : 16 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hGram
  have hSqrt : Real.sqrt (1/2 : ℝ) ≤ 71/100 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 71/100)]
    norm_num
  have hReserve : ρ * Real.sqrt (1/2) + A'/4 ≤ A' := by
    rw [hρA']
    nlinarith [mul_le_mul_of_nonneg_left hSqrt hA'.le]
  have hG : Real.sqrt Γ₁ ≤ ρ/16 := by linarith [hGram' Γ₁ (le_max_left ..)]
  have hG' : Γ₁ ≤ (A'/4)^2 := by
    have h₁ : Real.sqrt Γ₁ ≤ A'/4 := by rw [hρA'] at hG; linarith
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ₁)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2
  have hTrees : ρ * Real.sqrt (1/2) + 4*Real.sqrt Γ₁ ≤ A' := by
    have h₁ := mul_le_mul_of_nonneg_left hSqrt hρ
    rw [hρA'] at hG h₁
    linarith
  let d₀ (m : Fin 2) : ℂ := if m = 0 then 1 else (v (j+1))⁻¹
  let e (m : Fin 2) := ∑' l, nativePositionPlaneLabelMass κ A' R (L.directions m l)
    (d₀ m^(L.degree m l/2) • U m l)
  have hPrice (m : Fin 2) : e m ≤ M m := by
    have hNorm : ‖d₀ m‖ ≤ 201/200 := by
      by_cases hm : m = 0
      · simp [d₀, hm]; norm_num
      · simpa only [d₀, if_neg hm] using
          nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) hz'
    have hs : Real.sqrt ‖d₀ m‖ ≤ 25/24 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 25/24)]
      exact hNorm.trans (by norm_num)
    have hWidth : A' * Real.sqrt ‖d₀ m‖ ≤ A :=
      (mul_le_mul_of_nonneg_left hs hA'.le).trans_eq (by dsimp [A']; ring)
    exact nativePositionPlane_smul_familyMass_le L m κ A' A R hA'.le hR (d₀ m) hWidth U
  have hA₁ : ENNReal.ofReal θ₁ * e 0 ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left θ₁ θ₂)) (hPrice 0)).trans hAct
  let E := nativeJetPlaneFamilyMass (L.degree 0) κ ρ R R (L.directions 0) (U 0)
  have hE : E ≤ M 0 := by
    simpa only [E, M, nativeJetPlaneFamilyMass, norm_one, Real.sqrt_one, mul_one, one_pow, one_smul] using
      nativePositionPlane_smul_familyMass_le L 0 κ ρ A R hρ hR 1
        (by simpa only [norm_one, Real.sqrt_one, mul_one] using hρA) U
  have hA₂ : ENNReal.ofReal θ₂ * E ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right θ₁ θ₂)) hE).trans hAct
  let x := v (j+1)
  let y := v j
  let G := nativePositionShellGeometryPAtRatio D j (z (j+1))
  let H := nativePositionShellGeometryP D g j
  let r K d := nativePositionShellCoefficients L contacts K nativePositionTrimGeometryP d (v (j+1))
    U (nativePositionContactAtoms contacts a) 1
  let out := nativeJetPlaneFamilyMass (m := 1) (B.degree 1) κ ρ (R/2) (R/2) (B.directions 1)
  let δ := ENNReal.ofReal (C*‖g‖*decay (1/2)^j)
  have hδ : ‖z (j+1)-z j‖ₑ ≤ δ := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hChange i j g (mem_ball_zero_iff.mpr hg)).1
  have hDivδ : ENNReal.ofReal (51*‖x-y‖) ≤ 51*δ := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    apply mul_le_mul' le_rfl
    change ENNReal.ofReal ‖1+z (j+1)-(1+z j)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ofReal_norm]
    exact hδ
  have hCova := hCov i g j (z (j+1)) (z j) x (v (j+1))
    (hz.trans (by norm_num)) (hz'.trans (by norm_num)) (hz.trans (by norm_num))
    κ ρ A' hκ (hcap.trans (min_le_left ..)) hρ hA' L contacts U (nativePositionContactAtoms contacts a) 1
    (by simpa using hReserve) hG' (by simpa using hTrees) hDirs hU hA₁
  have hCovBound : out (r G x - r H x) ≤ (8*X A'+832*T)*(δ*M 1) := by
    refine hCova.trans ?_
    change ENNReal.ofReal (512*Γ₁/A'^2 * nativePositionPlaneTrimConstant κ) *
      e 1 * ENNReal.ofReal (8*‖z (j+1)-z j‖) + 832*T*‖z (j+1)-z j‖ₑ *
      ENNReal.ofReal θ₁ * e 1 * e 0 ≤ _
    have hX : ENNReal.ofReal (512*Γ₁/A'^2 * nativePositionPlaneTrimConstant κ) ≤ X A' :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left Γ₁ Γ₂) (by norm_num))
          (sq_nonneg _)) (nativePositionPlaneTrimConstant_nonneg κ))
    have hSmall : ENNReal.ofReal θ₁ * e 0 ≤ 1 := hA₁.trans (by norm_num)
    have hEight : ENNReal.ofReal (8*‖z (j+1)-z j‖) = 8*‖z (j+1)-z j‖ₑ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat, ofReal_norm]
    rw [hEight, add_mul]
    refine add_le_add ?_ ?_
    · calc
        _ ≤ X A' * M 1 * (8*δ) := mul_le_mul' (mul_le_mul' hX (hPrice 1)) (mul_le_mul' le_rfl hδ)
        _ = _ := by ac_rfl
    · calc
        _ = (832*T) * (‖z (j+1)-z j‖ₑ * e 1) * (ENNReal.ofReal θ₁ * e 0) := by ac_rfl
        _ ≤ (832*T) * (δ*M 1) * 1 := mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' hδ (hPrice 1))) hSmall
        _ = _ := mul_one _
  have hField' := hField i g j hz x
    (nativeDivisor_ne_zero_of_stepRatio_le D g (j+1) (hz'.trans (by norm_num)))
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) hz')
    κ A hκ (hcap.trans (min_le_right ..)) hA (hGram' Γ₂ (le_max_right ..)) L contacts U a hDirs hU hA₂
  have hFieldBound : out (r H x - r H y) ≤
      (51*((3/5 : ℝ≥0∞)+X (24/25*ρ)+96*T))*(δ*M 1) := by
    refine hField'.trans ?_
    have hX : ENNReal.ofReal (512*Γ₂/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ X (24/25*ρ) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right Γ₁ Γ₂) (by norm_num))
          (sq_nonneg _)) (nativePositionPlaneTrimConstant_nonneg κ))
    have hE' : 64*T*ENNReal.ofReal θ₂*E ≤ 64*T := by
      calc
        _ = 64*T*(ENNReal.ofReal θ₂*E) := by ac_rfl
        _ ≤ 64*T*1 := mul_le_mul' le_rfl (hA₂.trans (by norm_num))
        _ = _ := mul_one _
    calc
      _ ≤ ((3/5 : ℝ≥0∞)+X (24/25*ρ)+64*T+32*T)*((51*δ)*M 1) :=
        mul_le_mul' (add_le_add (add_le_add (add_le_add le_rfl hX) hE') le_rfl)
          (mul_le_mul' hDivδ le_rfl)
      _ = _ := by rw [add_assoc _ (64*T), ← add_mul, show (64+32 : ℝ≥0∞) = 96 by norm_num]; ac_rfl
  change out (r G x - r H y) ≤ _
  refine (nativeJetPlaneFamilyMass_sub_le (B.degree 1) κ ρ (R/2) (R/2) (B.directions 1)
    (r G x) (r H x) (r H y)).trans ?_
  rw [add_mul]
  exact add_le_add hCovBound hFieldBound

end TiltedIsing.Impl.Reference.Packet7R1
