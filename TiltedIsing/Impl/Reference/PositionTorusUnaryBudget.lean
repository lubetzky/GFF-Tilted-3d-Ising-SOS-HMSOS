-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
public import TiltedIsing.Impl.Reference.PositionTorusConnectedTrim
import all TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import all TiltedIsing.Impl.Reference.PositionTorusConnectedTrim
import Mathlib.Tactic

/-! # The proper unary torus budget on the shared Wick labels -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The shared torus unary coefficients, in incoming engineering units,
gain the degree reserve for at least one contracted pair. Field
normalization and the Taylor trim can then be applied to the same
measures. -/
theorem selectedPositionTorusProperUnary_engineeringMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {f m : ℕ} (hf : Even f) (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)), (∀ l, (dirs l).length ≤ 2) →
      ∀ (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure U.variation] (inputScale : ℂ) (a ρ : ℝ), 0 ≤ a → 0 < ρ → a + ρ/4 ≤ ρ → Γ ≤ (ρ/4)^2 →
      let Win := ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂U.variation
      let ν (K : NativePositionProperUnarySubset β) :=
        K.val.coefficient (nativePositionShellGeometryT D g j L) 0 (fun _ => dirs)
          (fun l => ⟨0,l⟩) (fun _ => U) (fun _ => inputScale) 1
      (∀ K, IsFiniteMeasure (ν K).variation) ∧
      (∑' K : NativePositionProperUnarySubset β,
        ENNReal.ofReal ((a*Real.sqrt R)^K.val.degree *
            R^(ordinaryJetOrder (K.val.directions (fun _ => dirs)))) *
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂(ν K).variation) ≤
        Win * ‖inputScale^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) *
          ENNReal.ofReal ((16*Γ/ρ^2)*ρ^f) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, H⟩ := selectedPositionTorusRetainedSubset_engineeringMass_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ κ hκ hcap f m hf β dirs hDirs U _ inputScale a ρ ha hρ hReserve hGram Win ν
  let E := Win * ‖inputScale^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs))
  let cost (K : NativePositionProperUnarySubset β) :=
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f-(K.val.slots l).card)) : ℝ≥0∞) *
        ENNReal.ofReal (a^K.val.degree * Γ^K.val.pairs)
  let : ∀ _ : Fin 1, IsFiniteMeasure U.variation := fun _ => inferInstance
  have hK (K : NativePositionProperUnarySubset β) := (H i g j hz hL κ hκ hcap K.val 0
    (fun _ => dirs) (fun _ => hDirs) (fun _ => hf)
    (fun (l : Fin m) => ⟨0,l⟩) (fun _ => inputScale) 1 a ha).1 (fun _ => U)
  refine ⟨fun K => (hK K).1, ?_⟩
  calc
    _ ≤ ∑' K, E * cost K := by
      apply ENNReal.tsum_le_tsum
      intro K
      refine (hK K).2.trans_eq ?_
      let Tree := (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun l => f-(K.val.slots l).card)) : ℝ≥0∞)
      change (∏ _ : Fin 1, Win) *
        (‖(1 : ℂ) * ((Nat.factorial 0 : ℕ) : ℂ)⁻¹ * ∏ _ : Fin 1, inputScale^(f/2)‖ₑ *
          ENNReal.ofReal ((Real.sqrt R)^(∑ _ : Fin 1, f) *
            R^(∑ _ : Fin 1, ordinaryJetOrder dirs) / R^(2*0 : ℕ)) *
        (Tree * ENNReal.ofReal (a^K.val.degree * B^0 * Γ^(K.val.pairs-0)))) = E * cost K
      simp only [Fin.prod_univ_one, Fin.sum_univ_one, Nat.factorial_zero, Nat.cast_one,
        inv_one, one_mul, pow_zero, Nat.mul_zero, div_one, Nat.sub_zero, mul_one]
      dsimp only [E, cost, Tree]
      ac_rfl
    _ = E * ∑' K, cost K := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl (planeUnary_reserve hf a ρ Γ hρ ha
      (zero_le_one.trans hΓ) hReserve hGram)

/-- The normalized proper unary torus rows pay the degree reserve and
the common trim constant on the same signed position labels. The
effective incoming weight `A` can absorb the marked field conversion. -/
theorem selectedPositionTorusProperUnary_trimmedMass_of_inputMass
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
      ∀ {f m : ℕ}, Even f → ∀ hm : m ≤ 1,
      ∀ (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2)),
        (∀ l, (dirs l).length ≤ 2) →
      ∀ (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
        (d ζ : ℂ) (ρ A : ℝ), 0 ≤ ρ → 0 < A →
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let trim (K : NativePositionProperUnarySubset β) := K.val.trim (fun _ => dirs) hm
      nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
        (T L) κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
        (fun l => l.1.val.trimmedCoefficient (nativePositionShellGeometryT D g j L)
          (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _))) 0 (fun _ => dirs) (fun l => ⟨0,l⟩) hm
          (fun _ => U) (fun _ => d) 1 ζ l.2) ≤
        ENNReal.ofReal (512*Γ/A^2 * nativePositionTorusTrimCost κ) *
        (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2) *
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂((d^(f/2)) • U).variation) := by
  obtain ⟨Γ, κ₀, hΓ, hκ₀, H⟩ := selectedPositionTorusProperUnary_engineeringMass_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap f m hf hm β dirs hDirs U _ d ζ ρ A hρ hA hReserve hGram trim
  let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
  let ν (K : NativePositionProperUnarySubset β) :=
    K.val.coefficient (nativePositionShellGeometryT D g j L) 0 (fun _ => dirs)
      (fun (l : Fin m) => ⟨0,l⟩) (fun _ => U) (fun _ => d) 1
  have ha : 0 ≤ a := mul_nonneg hρ (Real.sqrt_nonneg _)
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨hFinite, hBound⟩ := H i g j hz hL κ hκ.le hcap hf β dirs hDirs U d a A ha hA
    hReserve hGram
  refine (nativePositionTrimFamily_torus_mass_le trim (fun K => K.val.degree_pos) (T L) κ ρ R
    hR hκ hρ ζ ν hFinite).trans ?_
  refine (mul_le_mul' le_rfl
    (torusPretrim_family_mass_le _ (fun K => K.val.degree_even) _ (T L) κ ρ R hρ hR ζ⁻¹ ν)).trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hBound)).trans_eq ?_
  let C := nativePositionTorusTrimCost κ
  let W := ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂U.variation
  let Pwr := (Real.sqrt R)^f * R^(ordinaryJetOrder dirs)
  have hPwr : 0 ≤ Pwr := by dsimp only [Pwr]; positivity
  have hC : 0 ≤ C := by
    dsimp [C, nativePositionTorusTrimCost]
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
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← enorm_eq_nnnorm]
  calc
    _ = (8 * ENNReal.ofReal C * (ENNReal.ofReal (4/R^2 * R^m) *
        ENNReal.ofReal Pwr * ENNReal.ofReal ((16*Γ/A^2)*A^f))) * (‖d^(f/2)‖ₑ * W) := by
      change 8 * ENNReal.ofReal C * (ENNReal.ofReal (4/R^2 * R^m) *
        (W * ‖d^(f/2)‖ₑ * ENNReal.ofReal Pwr * ENNReal.ofReal ((16*Γ/A^2)*A^f))) = _
      ac_rfl
    _ = _ := by rw [hConst, mul_assoc]

end TiltedIsing.Impl.Reference.Packet7R1
