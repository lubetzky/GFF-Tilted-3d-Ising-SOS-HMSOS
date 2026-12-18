-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneChangedShellDecomposition
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.Reference.PlaneShellRatioInjection
import TiltedIsing.Impl.Reference.PlaneContactShift
import TiltedIsing.Impl.Reference.SelectedOutgoingDivisorMark
import TiltedIsing.Impl.Reference.SelectedShortLagRatioShift
import Mathlib.Tactic

/-! # The ordinary injection at a single changed shell -/

public section

open MeasureTheory Metric
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem ordinaryShell_incoming_eq
    {I C : Fin 2 → Type*} (L : NativePositionWordLabels I) (A : NativePositionWordLabels C)
    (G : NativePositionShellGeometry) (T : NativePositionTrimGeometry)
    (x y ζ : ℂ) (U : NativePositionWords L) (a : NativePositionWords A) :
    nativePositionShellCoefficients L A G T x ζ U a 0 =
      nativePositionShellCoefficients L A G T y ζ U a 0 := by
  funext l
  cases l with
  | carry i b => rfl
  | contact l => rfl
  | wick n p K hK b =>
    have hSector (k : Fin (n+1)) : nativePositionTupleSector 0 k = 0 :=
      Fin.cases rfl (fun _ => rfl) k
    simp only [nativePositionShellCoefficients, hSector, ite_true] <;> rfl

/-- The three ordinary contributions to a changed calendar entry have
the half-rate from the GMT17 input. The row before outgoing field division is
charged at the larger degree width. -/
theorem selectedPositionPlaneOrdinaryEntry_injection_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d C θ Γ κ₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ i w j (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let z := nativeStepRatio D g
      let v := nativeDivisor D g
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      (∀ k, ‖z k‖ ≤ 1/201) →
      ∀ κ A : ℝ, 0 < κ → κ ≤ κ₀ → 0 < A →
      let ρ := (24/25 : ℝ)*A
      ρ * Real.sqrt (‖(v (j+2))⁻¹‖/2) + A/4 ≤ A → Γ ≤ (A/4)^2 →
      ρ * Real.sqrt (‖(v (j+2))⁻¹‖/2) + 4*Real.sqrt Γ ≤ A →
      ∀ {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (U : NativePositionWords L),
      (∀ m l k, (L.directions m l k).length ≤ 2) →
      (∀ m l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U m l).variation) < ⊤) →
      let E := nativeJetPlaneFamilyMass (L.degree 0) κ A R R (L.directions 0) (U 0)
      ENNReal.ofReal θ * E ≤ 1/2 →
      let Q := nativePositionLocalWordLabels
      let rows k := nativePositionShellCoefficients L Q (nativePositionShellGeometryPAtRatio D j (z k))
        nativePositionTrimGeometryP (v k) (v (k+1)) U
        (nativePositionContactAtoms Q (nativePositionPrescribedContacts D g w (k+1)))
      let raw := nativePositionShellCoefficients L Q (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (v j) 1 U 0
      let B := nativePositionShellWordLabels L Q
      let M width := nativeJetPlaneFamilyMass (B.degree 0) κ width (R/2) (R/2) (B.directions 0)
      M ρ (rows (j+1) 0 - rows j 0) ≤
        ENNReal.ofReal (C * ‖g‖ * decay (1/2)^j) *
          (ENNReal.ofReal (512*Γ/A^2 * nativePositionPlaneTrimConstant κ) * E +
            832 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E^2 +
            M A (raw 0) + ENNReal.ofReal (ρ^4)) := by
  obtain ⟨S₁, hS₁, hChange⟩ := selectedNativeShortLagRatioShift_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hField⟩ := selectedPositionPlaneOrdinaryDivisorInjection_le_of_proposition10 support hsupport hPrinted
  obtain ⟨S₃, hS₃, hContact⟩ := selectedNativeOrdinaryContacts_planeShift_le_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ (min S₂ S₃), lt_min hS₁ (lt_min hS₂ hS₃), ?_⟩
  intro W b s P hs
  obtain ⟨d₁, C₁, hd₁, hC₁, hRatioChange⟩ := hChange P (hs.trans (min_le_left ..))
  obtain ⟨d₂, C₂, hd₂, hC₂, hDiv⟩ := hField P (hs.trans ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨d₃, C₃, hd₃, hC₃, hLocal⟩ := hContact P (hs.trans ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hCovariance⟩ := selectedPositionPlaneShell_ratioInjection_le_of_activity P
  let C := max (8*C₁) (max C₂ C₃)
  have hC : 0 < C := (show 0 < 8*C₁ by positivity).trans_le (le_max_left ..)
  refine ⟨min d₁ (min d₂ d₃), C, θ, Γ, κ₀, lt_min hd₁ (lt_min hd₂ hd₃), hC, hθ, hΓ, hκ₀, ?_⟩
  intro i w j g hg D z v R hz κ A hκ hcap hA ρ hReserve hGram hTrees I L U hDirs hWin
    E hAct Q rows raw B M
  let G := nativePositionShellGeometryPAtRatio D j (z (j+1))
  let H := nativePositionShellGeometryP D g j
  let a k := nativePositionContactAtoms Q (nativePositionPrescribedContacts D g w k)
  let X := v (j+1)
  let Y := v j
  let ζ := v (j+2)
  let ξ := v (j+1)
  let T := nativePositionTrimGeometryP
  have hR : 0 < R := by dsimp [R]; positivity
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hCov := hCovariance i g j (z (j+1)) (z j) X ζ
    ((hz j).trans (by norm_num)) ((hz (j+1)).trans (by norm_num)) ((hz j).trans (by norm_num))
    κ ρ A hκ hcap hρ hA L Q U (a (j+2)) 0 hReserve hGram hTrees hDirs hWin
    (by simpa only [E, nativeJetPlaneFamilyMass, nativePositionPlaneLabelMass, ite_true, one_pow,
      one_smul, Fin.val_zero, add_zero] using hAct)
  let e := ENNReal.ofReal (C * ‖g‖ * decay (1/2)^j)
  have hPow : 0 ≤ decay (1/2)^j := pow_nonneg (decay_pos _).le _
  have hHalf : decay (1/2) ≤ 1 := (decay_lt_one (by norm_num)).le
  have hr : ‖z (j+1) - z j‖ ≤ C₁ * ‖g‖ * decay (1/2)^j :=
    (hRatioChange i j g (mem_ball_zero_iff.mpr (hg.trans_le (min_le_left ..)))).1
  have h₁ : ENNReal.ofReal (8*‖z (j+1) - z j‖) ≤ e := by
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (8*C₁) * ‖g‖ * decay (1/2)^j := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left (8*C₁) (max C₂ C₃)) (norm_nonneg g)) hPow
  have h₂ : ‖z (j+1) - z j‖ₑ ≤ e := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg (z (j+1) - z j)])).trans h₁
  have hRate (K : ℝ) (hK : 0 ≤ K) (hKC : K ≤ C) :
      K * ‖g‖ * decay (1/2)^(j+1) ≤ C * ‖g‖ * decay (1/2)^j := by
    rw [pow_succ, ← mul_assoc]
    calc
      _ ≤ K * ‖g‖ * decay (1/2)^j * 1 :=
        mul_le_mul_of_nonneg_left hHalf (mul_nonneg (mul_nonneg hK (norm_nonneg g)) hPow)
      _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC (norm_nonneg g)) hPow
  have hOut := hDiv i j g (mem_ball_zero_iff.mpr
    (hg.trans_le ((min_le_right ..).trans (min_le_left ..)))) (hz (j+1)) (hz (j+2))
    L Q H T Y U (a (j+2)) κ A (R/2) hA.le (by positivity)
  have hAt := hLocal i w (j+1) g (hg.trans_le ((min_le_right ..).trans (min_le_right ..)))
    κ ρ (R/2) (by positivity)
  have hFieldBound : ENNReal.ofReal (C₂ * ‖g‖ * decay (1/2)^(j+1)) ≤ e :=
    ENNReal.ofReal_le_ofReal (hRate C₂ hC₂.le ((le_max_left ..).trans (le_max_right ..)))
  have hContactBound : ENNReal.ofReal (ρ^4 * C₃ * ‖g‖ * decay (1/2)^(j+1)) ≤ e * ENNReal.ofReal (ρ^4) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC.le (norm_nonneg g)) hPow)]
    apply ENNReal.ofReal_le_ofReal
    have := mul_le_mul_of_nonneg_left (hRate C₃ hC₃ ((le_max_right ..).trans (le_max_right ..))) (pow_nonneg hρ 4)
    nlinarith
  let row K d f c := nativePositionShellCoefficients L Q K T d f U c 0
  have hCov' : M ρ (row G X ζ (a (j+2)) - row H X ζ (a (j+2))) ≤
      e * (ENNReal.ofReal (512*Γ/A^2 * nativePositionPlaneTrimConstant κ) * E +
        832 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E^2) := by
    refine hCov.trans ?_
    simp only [ite_true, one_pow, one_smul]
    change ENNReal.ofReal (512*Γ/A^2 * nativePositionPlaneTrimConstant κ) * E *
        ENNReal.ofReal (8*‖z (j+1)-z j‖) +
      832 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) *
        ‖z (j+1)-z j‖ₑ * ENNReal.ofReal θ * E * E ≤ _
    rw [mul_add, pow_two]
    apply add_le_add
    · simpa only [mul_comm e] using mul_le_mul' le_rfl h₁
    · calc
        _ ≤ 832 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) *
          e * ENNReal.ofReal θ * E * E :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl h₂) le_rfl) le_rfl) le_rfl
        _ = _ := by simp only [pow_two]; ac_rfl
  have hDecomp := nativePositionPlaneShell_changedEntry_mass_le L Q G H T X Y ζ ξ
    U (a (j+2)) (a (j+1)) κ ρ (R/2) 0
  change M ρ (rows (j+1) 0 - rows j 0) ≤
    M ρ (row G X ζ (a (j+2)) - row H X ζ (a (j+2))) +
    M ρ (row H X ζ (a (j+2)) - row H Y ζ (a (j+2))) +
    M ρ (row H Y ζ (a (j+2)) - row H Y ξ (a (j+2))) + _ at hDecomp
  have hZero : row H X ζ (a (j+2)) = row H Y ζ (a (j+2)) :=
    ordinaryShell_incoming_eq L Q H T X Y ζ U (a (j+2))
  rw [hZero, sub_self] at hDecomp
  have hMZero : M ρ 0 = 0 := by simp [M, nativeJetPlaneFamilyMass]
  rw [hMZero, add_zero] at hDecomp
  refine hDecomp.trans ?_
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add
    (by simpa only [hZero] using hCov')
    (hOut.trans (mul_le_mul' hFieldBound le_rfl)))
    (hAt.trans hContactBound)

end TiltedIsing.Impl.Reference.Packet7R1
