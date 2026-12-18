-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
import TiltedIsing.Impl.Reference.PlanePrescribedVertexTelescope
import TiltedIsing.Impl.Reference.PlanePrescribedUnaryTrimDifference
import TiltedIsing.Impl.Reference.PositionPlaneShellRatio
import Mathlib.Tactic

/-! # Ordinary unary differences at prescribed ratios -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- For the proper unary plane branches at common ratios, the existing
degree reserve applies to the signed difference of the incoming words. -/
theorem selectedPositionPlaneProperUnary_trimmedInputDifferenceMassAtRatio_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ {f m : ℕ}, Even f → 0 < f → ∀ hm : m ≤ 1,
      ∀ (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2)),
        (∀ l, (dirs l).length ≤ 2) →
      ∀ (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
        (d ζ : ℂ) (ρ A : ℝ), 0 ≤ ρ → 0 < A →
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + A/4 ≤ A → Γ ≤ (A/4)^2 →
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂U.variation) < ⊤ →
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂V.variation) < ⊤ →
      let trim (K : NativePositionProperUnarySubset β) := K.val.trim (fun _ => dirs) hm
      let row (Y : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
          (l : NativePositionTrimFamilyLabel trim) :=
        l.1.val.trimmedCoefficient (nativePositionShellGeometryPAtRatio D j z)
          nativePositionTrimGeometryP 0 (fun _ => dirs) (fun l => ⟨0,l⟩) hm
          (fun _ => Y) (fun _ => d) 1 ζ l.2
      nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
        κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
        (row U - row V) ≤
        ENNReal.ofReal (2560*Γ/A^2 * (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
        (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂((d^(f/2)) • (U - V)).variation) := by
  classical
  obtain ⟨Γ, κ₁, hΓ, hκ₁, hBound⟩ :=
    selectedPositionPlaneProperUnary_trimmedMass_at_degreeReserve_of_inputMass P
  obtain ⟨Γ₂, κ₂, hΓ₂, hκ₂, hRatio⟩ :=
    selectedPositionPlaneProperUnary_trimmedRatioDifference_of_inputMass P
  obtain ⟨κ₃, hκ₃, hTel⟩ := selectedPositionPlaneRetainedSubset_trimmedCoefficientAtRatio_sub_eq_sum P
  refine ⟨max Γ Γ₂, min κ₁ (min κ₂ κ₃), hΓ.trans (le_max_left ..),
    lt_min hκ₁ (lt_min hκ₂ hκ₃), ?_⟩
  intro i g j z D R hNative hz κ hκ hcap f m hf hpos hm β dirs hDirs U V _ _ d ζ ρ A
    hρ hA hReserve hGram hU hV trim row
  have hUV : (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U - V).variation) < ⊤ := by
    refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_lt ?_
    rw [lintegral_add_measure]
    exact ENNReal.add_lt_top.mpr ⟨hU, hV⟩
  have hRow : row U - row V = row (U - V) := by
    funext l
    have h := hTel i g j z hNative hz κ hκ (hcap.trans (by simp)) l.1.val 0
      (fun _ => dirs) (fun _ => hDirs) (fun _ => ⟨.inl ⟨0,hpos⟩⟩)
      (fun (a : Fin m) => ⟨0,a⟩) hm (fun _ => U) (fun _ => V)
      (fun _ => d) 1 ζ l.2 (fun _ => hU) (fun _ => hV)
    dsimp only at h
    have hSingle (F : Fin (0 + 1) → VectorMeasure ((Fin l.1.val.degree ⊕ Fin m) → ℝ × ℝ) ℂ) :
        (∑ a, F a) = F 0 := Fin.sum_univ_one F
    rw [hSingle] at h
    have hWord :
        (fun a : Fin (0 + 1) => if a = 0 then U - V else if a < 0 then U else V) =
          fun _ => U - V := by
      funext a
      rw [Fin.eq_zero a]
      simp
    rw [hWord] at h
    exact h
  rw [hRow]
  let z₀ := nativeStepRatio D g j
  let row₀ (l : NativePositionTrimFamilyLabel trim) :=
    l.1.val.trimmedCoefficient (nativePositionShellGeometryPAtRatio D j z₀)
      nativePositionTrimGeometryP 0 (fun _ => dirs) (fun l => ⟨0,l⟩) hm
      (fun _ => U - V) (fun _ => d) 1 ζ l.2
  let mass := nativeJetPlaneFamilyMass (m := m) (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
    κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
  let C := 1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2
  let K := ENNReal.ofReal (512 * max Γ Γ₂ / A^2 * C)
  let X := ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2) *
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂((d^(f/2)) • (U - V)).variation
  have hCoeff (γ : ℝ) (hγ : γ ≤ max Γ Γ₂) :
      ENNReal.ofReal (512*γ/A^2*C) ≤ K :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hγ (by norm_num)) (sq_nonneg _))
      (nativePositionPlaneTrimConstant_nonneg κ))
  have h₀ : mass row₀ ≤ K * X := by
    refine le_trans ?_ (mul_le_mul' (hCoeff Γ (le_max_left ..)) le_rfl)
    exact hBound i g j (hNative.trans (by norm_num)) κ hκ (hcap.trans (min_le_left ..))
      hf hpos hm β dirs hDirs (U - V) d ζ ρ A hρ hA hReserve ((le_max_left ..).trans hGram) hUV
  have hδ : ‖z-z₀‖ ≤ 1/2 := (norm_sub_le _ _).trans (by dsimp [z₀]; linarith)
  have h₁ : mass (row (U-V) - row₀) ≤ K * X * 4 := by
    calc
      _ ≤ ENNReal.ofReal (512*Γ₂/A^2*C) * X * ENNReal.ofReal (8*‖z-z₀‖) :=
        hRatio i g j z z₀ hNative hz hNative κ hκ (hcap.trans (by simp)) hf hpos hm
          β dirs hDirs (U - V) d ζ ρ A hρ hA hReserve ((le_max_right ..).trans hGram) hUV
      _ ≤ _ := mul_le_mul' (mul_le_mul' (hCoeff Γ₂ (le_max_right ..)) le_rfl) (by
        simpa only [ENNReal.ofReal_ofNat] using
          ENNReal.ofReal_le_ofReal (show 8*‖z-z₀‖ ≤ 4 by linarith))
  have hTriangle : mass (row (U-V)) ≤ mass (row (U-V) - row₀) + mass row₀ := by
    simpa only [mass, sub_zero] using nativeJetPlaneFamilyMass_sub_le (m := m)
      (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree) κ ρ (R/2) (R/2)
      (fun l => (trim l.1).directions l.2) (row (U-V)) row₀ 0
  calc
    mass (row (U-V)) ≤ K * X * 4 + K * X := hTriangle.trans (add_le_add h₁ h₀)
    _ = (5*K)*X := by ring
    _ = _ := by
      dsimp only [K, X, C]
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
      congr 2
      ring

end TiltedIsing.Impl.Reference.Packet7R1
