-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedUnaryRatioDifference
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import TiltedIsing.Impl.Reference.PositionPlaneTrimDifference
import Mathlib.Tactic

/-! # The unary ratio change in the normalized plane Taylor branches -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The normalized unary ratio mark keeps its one-pair degree reserve
after the fixed plane trim. -/
theorem selectedPositionPlaneProperUnary_trimmedRatioDifference_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z z' : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖z'‖ ≤ 1/4 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ {f m : ℕ}, Even f → 0 < f → ∀ hm : m ≤ 1,
      ∀ (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2)),
        (∀ l, (dirs l).length ≤ 2) →
      ∀ (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
        (d ζ : ℂ) (ρ A : ℝ), 0 ≤ ρ → 0 < A →
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + A/4 ≤ A → Γ ≤ (A/4)^2 →
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂U.variation) < ⊤ →
      let trim (K : NativePositionProperUnarySubset β) := K.val.trim (fun _ => dirs) hm
      let row a (l : NativePositionTrimFamilyLabel trim) :=
        l.1.val.trimmedCoefficient (nativePositionShellGeometryPAtRatio D j a)
          nativePositionTrimGeometryP 0 (fun _ => dirs) (fun l => ⟨0,l⟩) hm
          (fun _ => U) (fun _ => d) 1 ζ l.2
      nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
        κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (row z - row z') ≤
        ENNReal.ofReal (512*Γ/A^2 * (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
        (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂((d^(f/2)) • U).variation) *
        ENNReal.ofReal (8*‖z-z'‖) := by
  obtain ⟨Γ, κ₁, hΓ, hκ₁, hUnary⟩ := selectedPositionPlaneProperUnary_engineeringRatioDifference_of_inputMass P
  obtain ⟨κ₂, hκ₂, hRaw⟩ := selectedPositionPlaneRetainedSubset_weightedMass_lt_top_atRatio P
  refine ⟨Γ, min κ₁ κ₂, hΓ, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j z z' D R hg hz hz' κ hκ hcap f m hf hpos hm β dirs hDirs U d ζ ρ A hρ hA hReserve hGram hWin trim row
  let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
  let ν a (K : NativePositionProperUnarySubset β) :=
    K.val.coefficient (nativePositionShellGeometryPAtRatio D j a) 0 (fun _ => dirs)
      (fun (l : Fin m) => ⟨0,l⟩) (fun _ => U) (fun _ => d) 1
  have ha : 0 ≤ a := mul_nonneg hρ (Real.sqrt_nonneg _)
  have hR : 0 < R := by dsimp [R]; positivity
  have hWeight (a : ℂ) (ha : ‖a‖ ≤ 1/4) (K : NativePositionProperUnarySubset β) :=
    hRaw i g j a hg ha κ hκ.le (hcap.trans (min_le_right ..)) K.val 0 (fun _ => dirs)
      (fun _ => hDirs) (fun _ => ⟨.inl ⟨0,hpos⟩⟩) (fun (l : Fin m) => ⟨0,l⟩)
      (fun _ => U) (fun _ => d) 1 (fun _ => hWin)
  have hFinite (a : ℂ) (ha : ‖a‖ ≤ 1/4) (K : NativePositionProperUnarySubset β) :
      IsFiniteMeasure (ν a K).variation := by
    let : Nonempty (Fin K.val.degree ⊕ Fin m) := ⟨.inl ⟨0, K.val.degree_pos⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt
      (hWeight a ha K)
  have hSubFinite (K : NativePositionProperUnarySubset β) :
      IsFiniteMeasure ((ν z - ν z') K).variation := by
    let := hFinite z hz K
    let := hFinite z' hz' K
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hRows : row z - row z' =
      nativePositionTrimFamily trim nativePositionTrimGeometryP ζ (ν z - ν z') := by
    funext l
    let := hFinite z hz l.1
    let := hFinite z' hz' l.1
    have h := (trim l.1).plane_measure_sub_of_weighted R κ hR hκ (ν z l.1) (ν z' l.1)
      (hWeight z hz l.1) (hWeight z' hz' l.1) l.2
    change (ζ⁻¹^(l.1.val.degree/2)) • (trim l.1).measure nativePositionTrimGeometryP (ν z l.1) l.2 -
      (ζ⁻¹^(l.1.val.degree/2)) • (trim l.1).measure nativePositionTrimGeometryP (ν z' l.1) l.2 =
      (ζ⁻¹^(l.1.val.degree/2)) • (trim l.1).measure nativePositionTrimGeometryP (ν z l.1 - ν z' l.1) l.2
    rw [← smul_sub]
    exact congrArg (fun x => (ζ⁻¹^(l.1.val.degree/2)) • x) h.symm
  rw [hRows]
  refine (nativePositionTrimFamily_plane_mass_le trim (fun K => K.val.degree_pos) κ ρ R
    hκ hρ hR ζ (ν z - ν z') hSubFinite).trans ?_
  refine (mul_le_mul' le_rfl
    (planePretrim_family_mass_le _ (fun K => K.val.degree_even) _ κ ρ R hρ hR ζ⁻¹ (ν z - ν z'))).trans ?_
  have hBound := hUnary i g j z z' hg hz hz' κ hκ.le (hcap.trans (min_le_left ..))
    hf hpos β dirs hDirs U d a A ha hA hReserve hGram hWin
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hBound)).trans_eq ?_
  let C := 1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2
  let W := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂U.variation
  let Pwr := (Real.sqrt R)^f * R^(ordinaryJetOrder dirs)
  have hPwr : 0 ≤ Pwr := by dsimp only [Pwr]; positivity
  have hC : 0 ≤ C := by
    dsimp [C, nativePositionPlaneTrimCost]
    positivity
  have hConst :
      8 * ENNReal.ofReal C * (ENNReal.ofReal (4/R^2 * R^m) *
        ENNReal.ofReal Pwr * ENNReal.ofReal ((16*Γ/A^2)*A^f)) =
        ENNReal.ofReal (512*Γ/A^2*C) *
          ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4/R^2 * R^m),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4/R^2 * R^m) * Pwr),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8*C),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 512*Γ/A^2*C)]
    congr 1
    dsimp only [Pwr]
    rw [pow_add]
    ring
  let S := ENNReal.ofReal (8*‖z-z'‖)
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm]
  calc
    _ = ((8 * ENNReal.ofReal C * (ENNReal.ofReal (4/R^2 * R^m) *
        ENNReal.ofReal Pwr * ENNReal.ofReal ((16*Γ/A^2)*A^f))) * (‖d^(f/2)‖ₑ * W)) * S := by
      dsimp only [R, S, W, C, Pwr]
      ac_rfl
    _ = _ := by
      rw [hConst]
      dsimp only [C, W, S]
      ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
