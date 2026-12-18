-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnBareContact
public import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import TiltedIsing.Impl.Reference.PositionTorusUnaryBudget
import TiltedIsing.Impl.Reference.PositionUnaryContactSeries
import Mathlib.Tactic

/-! # Scale-independent unary contact budget for a marked input -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The proper unary rows which land at a marked contact pay the pair
reserve and the inverse square of the retained degree weight. -/
theorem selectedPositionTorusMarkedUnaryContact_enorm_le_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {f : ℕ}, Even f → ∀ (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)), (∀ l, (dirs l).length ≤ 2) →
      ∀ (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure U.variation] (d : ℂ) (a A : ℝ),
        0 < a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      ∀ l : NativePositionLocalLabel 1,
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let row (K : NativePositionProperUnarySubset β) :=
        K.val.coefficient (nativePositionShellGeometryT D g j L) 0 (fun _ => dirs)
          (fun k => ⟨0,k⟩) (fun _ => U) (fun _ => d) 1
      (∑' K : NativePositionProperUnarySubset β,
        ‖nativePositionContactAmplitude (K.val.trim (fun _ => dirs) (by decide : 1 ≤ 1))
          (nativePositionTrimGeometryT (T L) R hR) K.val.colors 1 (row K) l‖ₑ) ≤
        ENNReal.ofReal ((a^2)⁻¹ * (16*Γ/A^2)) *
          nativeJetMass (T L) κ A R R dirs (d^(f/2) • U) := by
  obtain ⟨Γ, κ₀, hΓ, hκ₀, hBudget⟩ := selectedPositionTorusProperUnary_engineeringMass_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap f hf β dirs hdirs U _ d a A ha hA hreserve hΓA l hR row
  let Wout (K : NativePositionProperUnarySubset β) :=
    ENNReal.ofReal ((a*Real.sqrt R)^K.val.degree *
      R^(ordinaryJetOrder (K.val.directions (fun _ => dirs)))) *
      ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(row K).variation
  let Win := ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂U.variation
  have hE := (hBudget i g j hz hL κ hκ.le hcap hf β dirs hdirs U d a A ha.le hA hreserve hΓA).2
  have hmass {n : ℕ} (ds : Fin n → List (Fin 2)) (u : VectorMeasure ((Fin n ⊕ Fin 1) → ℝ × ℝ) ℂ)
      (ω : ℝ) (hω : 0 ≤ ω) :
      nativeJetMass (T L) κ ω R R ds u =
        ENNReal.ofReal R⁻¹ *
          (ENNReal.ofReal ((ω * Real.sqrt R)^n * R^ordinaryJetOrder ds) *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂u.variation) := by
    have hweight :
        ω^n * (Real.sqrt R)^n * R^(ordinaryJetOrder ds+1) / R^2 =
          R⁻¹ * ((ω * Real.sqrt R)^n * R^ordinaryJetOrder ds) := by
      rw [pow_add, pow_one, mul_pow]
      field_simp
    rw [nativeJetMass, ← mul_assoc (ENNReal.ofReal R⁻¹),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ R⁻¹), hweight] <;> rfl
  calc
    _ ≤ ∑' K, ENNReal.ofReal ((a^2)⁻¹) *
        nativeJetMass (T L) κ a R R (K.val.directions (fun _ => dirs)) (row K) := by
      exact ENNReal.tsum_le_tsum fun K => nativePositionMarkedContactAmplitudeT_enorm_le_of_mass
        (K.val.trim (fun _ => dirs) (by decide : 1 ≤ 1)) (T L) κ R a hR hκ ha K.val.colors
        (row K) l
    _ = ENNReal.ofReal ((a^2)⁻¹) * (ENNReal.ofReal R⁻¹ * ∑' K, Wout K) := by
      simp only [hmass _ _ a ha.le, Wout, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal ((a^2)⁻¹) * (ENNReal.ofReal R⁻¹ *
        (Win * ‖d^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^ordinaryJetOrder dirs) *
          ENNReal.ofReal ((16*Γ/A^2)*A^f))) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hE)
    _ = _ := by
      rw [hmass _ _ A hA.le]
      have hcoeff : ENNReal.ofReal ((A * Real.sqrt R)^f * R^ordinaryJetOrder dirs) =
          ENNReal.ofReal (A^f) * ENNReal.ofReal ((Real.sqrt R)^f * R^ordinaryJetOrder dirs) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_pow, mul_assoc]
      simp only [Win, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
        smul_eq_mul, ← enorm_eq_nnnorm, hcoeff]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (a^2)⁻¹),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 16*Γ/A^2)]
      ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
