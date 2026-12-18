-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedEngineeringDifference
import all TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import Mathlib.Tactic

/-! # The proper unary branches under a prescribed ratio change -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The proper unary terms retain their degree reserve under a single
change of the covariance ratio. -/
theorem selectedPositionPlaneProperUnary_engineeringRatioDifference_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z z' : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖z'‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {f m : ℕ} (hf : Even f) (hpos : 0 < f) (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)), (∀ l, (dirs l).length ≤ 2) →
      ∀ (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
        (inputScale : ℂ) (a ρ : ℝ), 0 ≤ a → 0 < ρ → a + ρ/4 ≤ ρ → Γ ≤ (ρ/4)^2 →
      let Win := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂U.variation
      Win < ⊤ →
      let ν z (K : NativePositionProperUnarySubset β) :=
        K.val.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 (fun _ => dirs)
          (fun l => ⟨0,l⟩) (fun _ => U) (fun _ => inputScale) 1
      (∑' K : NativePositionProperUnarySubset β,
        ENNReal.ofReal ((a*Real.sqrt R)^K.val.degree *
            R^(ordinaryJetOrder (K.val.directions (fun _ => dirs)))) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(ν z K - ν z' K).variation) ≤
        Win * ‖inputScale^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) *
          ENNReal.ofReal ((16*Γ/ρ^2)*ρ^f) * ENNReal.ofReal (8*‖z-z'‖) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, H⟩ := selectedPositionPlaneRetainedSubset_engineeringDifference_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j z z' D R hg hz hz' κ hκ hcap f m hf hpos β dirs hDirs U inputScale a ρ ha hρ hReserve hGram Win hWin ν
  let slots : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, hpos⟩⟩
  let E := Win * ‖inputScale^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs))
  let cost (K : NativePositionProperUnarySubset β) :=
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f-(K.val.slots l).card)) : ℝ≥0∞) *
        ENNReal.ofReal (a^K.val.degree * Γ^K.val.pairs)
  have hK (K : NativePositionProperUnarySubset β) := H i g j z z' hg hz hz' κ hκ hcap K.val 0
    (fun _ => dirs) (fun _ => hDirs) (fun _ => slots)
    (fun (l : Fin m) => ⟨0,l⟩) (fun _ => U) (fun _ => inputScale) 1 a ha (fun _ => hWin)
  let S := ENNReal.ofReal (8*‖z-z'‖)
  calc
    _ ≤ ∑' K, E * cost K * S := by
      apply ENNReal.tsum_le_tsum
      intro K
      refine (hK K).trans_eq ?_
      simp only [S, Nat.cast_zero, mul_zero, zero_add]
      apply congrArg (· * ENNReal.ofReal (8*‖z-z'‖))
      let Tree := (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun l => f-(K.val.slots l).card)) : ℝ≥0∞)
      change (∏ _ : Fin 1, Win) *
        (‖(1 : ℂ) * ((Nat.factorial 0 : ℕ) : ℂ)⁻¹ * ∏ _ : Fin 1, inputScale^(f/2)‖ₑ *
          ENNReal.ofReal ((Real.sqrt R)^(∑ _ : Fin 1, f) *
            R^(∑ _ : Fin 1, ordinaryJetOrder dirs) / R^(2*0 : ℕ))) *
        (Tree * ENNReal.ofReal (a^K.val.degree * B^0 * Γ^(K.val.pairs-0))) = E * cost K
      simp only [Fin.prod_univ_one, Fin.sum_univ_one, Nat.factorial_zero, Nat.cast_one,
        inv_one, one_mul, pow_zero, Nat.mul_zero, div_one, Nat.sub_zero, mul_one]
      change Win * (‖inputScale^(f/2)‖ₑ *
        ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs))) *
        (Tree * ENNReal.ofReal (a^K.val.degree * Γ^K.val.pairs)) =
        (Win * ‖inputScale^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs))) *
        (Tree * ENNReal.ofReal (a^K.val.degree * Γ^K.val.pairs))
      ac_rfl
    _ = (E * ∑' K, cost K) * S := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl (planeUnary_reserve hf a ρ Γ hρ ha
      (zero_le_one.trans hΓ) hReserve hGram)) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
