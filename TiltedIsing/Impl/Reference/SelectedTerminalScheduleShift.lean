-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedContactRows
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.Reference.PlaneTerminalNormalization
import all TiltedIsing.Impl.Reference.PlaneTerminalScheduleVariation
import TiltedIsing.Impl.Reference.SelectedShortLagRatioShift
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

/-! # The normalized terminal change at adjacent depths with common incoming words -/

public section

open MeasureTheory Metric
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem selectedCoincidenceUnit_inv
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    (((c/2)^3 * (packet7C3Parameters D).sqrtDisc : ℝ)⁻¹ * (c/2 : ℂ)^2)⁻¹ =
      (s.val/2 : ℝ) := by
  intro D c
  let Δ := (packet7C3Parameters D).sqrtDisc
  have hD : D.shell.dStar.val = s.val / 2 := congrArg (fun x => x.val / 2) (P.chart i.1 i.2).1
  have hΔ : 0 < Δ := (packet7C3Parameters D).sqrtDisc_pos
  have hc : c / 2 = s.val / (2 * Δ) := by
    change packet7InitialRadius D / 2 = _
    unfold packet7InitialRadius
    rw [hD, ← packet7C3_discriminant_eq]
    change 2 * (s.val / 2) / Δ / 2 = _
    ring
  have hc' : 0 < c := packet7InitialRadius_pos D
  have hprod : (c/2)*Δ = s.val/2 := by rw [hc]; field_simp
  push_cast
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc'.ne'
  have hΔC : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have hprodC : (c/2 : ℂ)*(Δ : ℂ) = (s.val : ℂ)/2 := by exact_mod_cast hprod
  change ((((c/2 : ℂ)^3 * (Δ : ℂ))⁻¹ * (c/2 : ℂ)^2))⁻¹ = _
  rw [← hprodC]
  field_simp

/-- At fixed incoming words the aligned terminal shell change, including
its outgoing source division, costs a half-rate increment times the
incoming marked mass. The terminal label, orientation and period-free
geometry are common to both readouts. -/
theorem selectedPositionPlaneMarkedContactRow_terminalShift_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d B θ Γ κ₀ : ℝ, 0 < d ∧ 0 < B ∧ 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        g ∈ ball (0 : ℂ) d → (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) →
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
          let row k := nativePositionPlaneMarkedContactRow labels
            (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g k)) (nativeDivisor D g k) U l
          (∑' τ, ‖row (j+1) τ / nativeSourceUnitAtomAmplitude D g (j+2) -
              row j τ / nativeSourceUnitAtomAmplitude D g (j+1)‖ₑ) ≤
            ENNReal.ofReal (B * ‖g‖ * decay (1/2)^j) * ENNReal.ofReal ((a^2)⁻¹) * M := by
  obtain ⟨S, hS, hRatio⟩ := selectedNativeShortLagRatioShift_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨d, B, hd, hB, hRate⟩ := hRatio P hs
  obtain ⟨θa, Γa, κa, hθa, hΓa, hκa, hAbs⟩ :=
    selectedPositionPlaneMarkedContactRow_enorm_tsum_le_of_activity_atDivisor P
  obtain ⟨θd, Γd, κd, hθd, hΓd, hκd, hDiff⟩ :=
    selectedPositionPlaneMarkedContactRow_scheduleDifference_enorm_tsum_le P
  have hsPos : 0 < s.val := s.property
  refine ⟨d, 3276*s.val*B, max θa θd, max Γa Γd, min κa κd, hd, by positivity,
    hθa.trans_le (le_max_left ..), hΓa.trans (le_max_left ..), lt_min hκa hκd, ?_⟩
  intro i g j D R hg hz κ hκ hcap I labels U ρ hρ hWidth hDirs hWin A a E M hSmall l row
  let C := ENNReal.ofReal ((a^2)⁻¹)
  let F := ENNReal.ofReal (B*‖g‖*decay (1/2)^j)
  let Sₑ := ENNReal.ofReal s.val
  have hR : 0 < R := by dsimp [R]; positivity
  have hQuarter (k : ℕ) : ‖nativeStepRatio D g k‖ ≤ 1/4 := (hz k).trans (by norm_num)
  have hNe (k : ℕ) : nativeDivisor D g k ≠ 0 :=
    nativeDivisor_ne_zero_of_stepRatio_le D g k ((hz k).trans (by norm_num))
  have hInv (k : ℕ) : ‖(nativeDivisor D g k)⁻¹‖ ≤ 201/200 :=
    nativeDivisor_inv_norm_le_of_smallStepRatio D g k (hz k)
  have hZ : ‖nativeStepRatio D g (j+1) - nativeStepRatio D g j‖ₑ ≤ F := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hRate i j g hg).1)
  have hCarry : ‖nativeCarry D (j+1) g - nativeCarry D j g‖ₑ ≤ F := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hRate i j g hg).2)
  have hDiv : ‖nativeDivisor D g (j+1) - nativeDivisor D g j‖ₑ ≤ F := by
    change ‖(1 + nativeStepRatio D g (j+1)) - (1 + nativeStepRatio D g j)‖ₑ ≤ F
    rwa [add_sub_add_left_eq_sub]
  have hWidth' (Γ : ℝ) (hΓ : Γ ≤ max Γa Γd) : 20*Real.sqrt Γ ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓ) (by norm_num)).trans hWidth
  have hAct (θ : ℝ) (hθ : θ ≤ max θa θd) : ENNReal.ofReal θ * E ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hθ) le_rfl).trans hSmall
  have hDiffRow : (∑' τ, ‖row (j+1) τ - row j τ‖ₑ) ≤ 3273*F*C*M := by
    have h := hDiff i g j (nativeStepRatio D g (j+1)) (nativeStepRatio D g j)
      (nativeDivisor D g (j+1)) (nativeDivisor D g j) (hQuarter j) (hQuarter (j+1)) (hQuarter j)
      (hNe (j+1)) (hNe j) (hInv (j+1)) (hInv j) κ hκ (hcap.trans (min_le_right ..))
      labels U ρ hρ (hWidth' Γd (le_max_right ..)) hDirs hWin (hAct θd (le_max_right ..)) l
    refine h.trans ((mul_le_mul' (mul_le_mul' (add_le_add (mul_le_mul' le_rfl hZ)
      (mul_le_mul' le_rfl hDiv)) le_rfl) le_rfl).trans_eq ?_)
    change (60*F + 3213*F)*C*M = 3273*F*C*M
    rw [← add_mul]
    norm_num
  have hAbsRow : (∑' τ, ‖row j τ‖ₑ) ≤ 3*C*M := by
    have hA : 0 < A := by dsimp [A]; positivity
    have ha : 0 < a := half_pos hA
    have hSqrt : Real.sqrt Γa ≤ A/8 := by
      have h := hWidth' Γa (le_max_left ..)
      dsimp [A]; linarith
    have hRoot := Real.sq_sqrt (zero_le_one.trans hΓa)
    have hGram : Γa ≤ (A/4)^2 := by
      rw [← hRoot]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hSqrt.trans (by linarith)) _
    have hRes : a + 4*Real.sqrt Γa ≤ A := by dsimp [a]; linarith
    have hAbs' := hAbs i g j ((hQuarter j).trans (by norm_num)) κ hκ (hcap.trans (min_le_left ..))
      labels U (nativeDivisor D g j) a A ha hA (by dsimp [a]; linarith) hGram hRes hDirs hWin
      (hAct θa (le_max_left ..)) l
    exact hAbs'.trans (mul_le_mul' le_rfl
      (terminal_converted_mass_le labels κ ρ R hρ.le hR _ ((hInv j).trans (by norm_num)) U))
  let c := packet7InitialRadius D
  let unit : ℂ := ((c/2)^3 * (packet7C3Parameters D).sqrtDisc : ℝ)⁻¹ * (c/2 : ℂ)^2
  have hUnit : unit⁻¹ = (s.val/2 : ℝ) := selectedCoincidenceUnit_inv P i
  have hsHalf : 0 ≤ s.val/2 := by positivity
  have hUnitE : ‖unit⁻¹‖ₑ ≤ Sₑ := by
    rw [hUnit, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsHalf]
    exact ENNReal.ofReal_le_ofReal (by linarith [s.property])
  have hNextE : ‖(nativeSourceUnitAtomAmplitude D g (j+2))⁻¹‖ₑ ≤ Sₑ := by
    have hMul : nativeSourceUnitAtomAmplitude D g (j+2) = nativeDivisor D g (j+2) * unit := by
      simp only [nativeSourceUnitAtomAmplitude, unit, c, mul_assoc]
    rw [hMul, mul_inv_rev, mul_comm unit⁻¹]
    rw [hUnit, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hsHalf]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (hInv (j+2)) hsHalf).trans (by linarith [s.property]))
  refine (nativeSourceUnitAtomAmplitude_normalizedRows_enorm_le D g j (row (j+1)) (row j)).trans ?_
  calc
    _ ≤ Sₑ * (3273*F*C*M) + Sₑ * F * (3*C*M) :=
      add_le_add (mul_le_mul' hNextE hDiffRow) (mul_le_mul' (mul_le_mul' hUnitE hCarry) hAbsRow)
    _ = (3273+3)*Sₑ*F*C*M := by rw [add_mul, add_mul, add_mul, add_mul]; ac_rfl
    _ = _ := by
      dsimp only [Sₑ, F, C]
      rw [show (3273+3 : ℝ≥0∞) = 3276 by norm_num,
        ← ENNReal.ofReal_ofNat 3276, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3276),
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hsPos.le)]
      congr 3 <;> ring

end TiltedIsing.Impl.Reference.Packet7R1
