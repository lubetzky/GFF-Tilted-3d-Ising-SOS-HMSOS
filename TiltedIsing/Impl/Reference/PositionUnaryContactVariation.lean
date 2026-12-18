-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusUnaryBudget
public import TiltedIsing.Impl.Reference.PositionContactVariation
import TiltedIsing.Impl.Reference.PositionTorusHistoryTelescope
import Mathlib.Tactic

/-! # Pretrim contact budgets for proper unary torus rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The actual proper unary subsets give an absolutely summable signed
local coefficient, with the pretrim degree reserve on the input difference. -/
theorem selectedPositionTorusProperUnaryContact_difference_enorm_le_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)] (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {f : ℕ} (m : Fin 2) (_hf : Even f) (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)), (∀ l, (dirs l).length ≤ 2) →
      ∀ (U V : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
        (d ζ : ℂ) (a A : ℝ), 0 < a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let spatial (Y : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂Y.variation
      spatial U < ⊤ → spatial V < ⊤ →
      ∀ l : NativePositionLocalLabel m,
      let C := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
        ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)
      let row (Y : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
          (K : NativePositionProperUnarySubset β) :=
        K.val.coefficient (nativePositionShellGeometryT D g j L) 0 (fun _ => dirs)
          (fun l => ⟨0,l⟩) (fun _ => Y) (fun _ => d) 1
      let contact (Y : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
          (K : NativePositionProperUnarySubset β) :=
        nativePositionContactAmplitude (K.val.trim (fun _ => dirs) (nativePositionSourceDegree_le m))
          (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
          K.val.colors ζ (row Y K) l
      let B (Y : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
        C * (spatial Y * ‖d^(f/2)‖ₑ *
          ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) *
          ENNReal.ofReal ((16*Γ/A^2)*A^f))
      (∑' K, ‖contact U K‖ₑ) ≤ B U ∧ (∑' K, ‖contact V K‖ₑ) ≤ B V ∧
      (∑' K, ‖contact U K - contact V K‖ₑ) ≤ B (U - V) ∧
        ‖(∑' K, contact U K) - (∑' K, contact V K)‖ₑ ≤ B (U - V) := by
  classical
  obtain ⟨Γ, κ₀, hΓ, hκ₀, hBudget⟩ := selectedPositionTorusProperUnary_engineeringMass_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap f m hf β dirs hDirs U V _ _
    d ζ a A ha hA hReserve hGram spatial hU hV l C row contact B
  have hR : 0 < R := by dsimp [R]; positivity
  let engineering (Y : ∀ K : NativePositionProperUnarySubset β,
      VectorMeasure ((Fin K.val.degree ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
    ∑' K, ENNReal.ofReal ((a*Real.sqrt R)^K.val.degree *
        R^(ordinaryJetOrder (K.val.directions (fun _ => dirs)))) *
      ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(Y K).variation
  let bound (Y : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
    spatial Y * ‖d^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) *
      ENNReal.ofReal ((16*Γ/A^2)*A^f)
  have hRow (Y : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ) [IsFiniteMeasure Y.variation] :
      (∀ K, IsFiniteMeasure (row Y K).variation) ∧ engineering (row Y) ≤ bound Y :=
    hBudget i g j hz hL κ hκ.le hcap hf β dirs hDirs Y d a A ha.le hA hReserve hGram
  have hTop (Y : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
      (hY : spatial Y < ⊤) : bound Y < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hY enorm_lt_top)
      ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hSum (Y : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure Y.variation] : (∑' K, ‖contact Y K‖ₑ) ≤ B Y := by
    have := (hRow Y).1
    calc
      _ ≤ ∑' K : NativePositionProperUnarySubset β, C *
          (ENNReal.ofReal ((a*Real.sqrt R)^K.val.degree *
            R^(ordinaryJetOrder (K.val.directions (fun _ => dirs)))) *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(row Y K).variation) := by
        apply ENNReal.tsum_le_tsum
        intro K
        exact nativePositionContactAmplitudeT_enorm_le_engineeringMass
          (K.val.trim (fun _ => dirs) (nativePositionSourceDegree_le m)) (T L) κ R a hR hκ ha
          K.val.colors ζ (row Y K) l
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (hRow Y).2
  have hEq : row U - row V = row (U - V) := by
    funext K
    change row U K - row V K = row (U - V) K
    have : ∀ _ : Fin 1, IsFiniteMeasure U.variation := fun _ => inferInstance
    have : ∀ _ : Fin 1, IsFiniteMeasure V.variation := fun _ => inferInstance
    have ht := K.val.coefficientT_sub_eq_sum D g j hL 0 (fun _ => dirs)
      (fun (l : Fin m.val) => ⟨0,l⟩) (fun _ => U) (fun _ => V) (fun _ => d) 1
    dsimp only at ht
    have hUniv : (Finset.univ : Finset (Fin (0+1))) = {0} := by decide
    have hZero (k : Fin (0+1)) : k = 0 := Fin.ext (by omega)
    simpa only [row, hUniv, Finset.sum_singleton, hZero, ite_true] using ht
  have := (hRow U).1
  have := (hRow V).1
  have : IsFiniteMeasure (U - V).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hContact (K : NativePositionProperUnarySubset β) :
      contact U K - contact V K = contact (U - V) K := by
    change nativePositionContactAmplitude _ _ _ _ (row U K) _ -
      nativePositionContactAmplitude _ _ _ _ (row V K) _ =
      nativePositionContactAmplitude _ _ _ _ (row (U - V) K) _
    rw [← nativePositionContactAmplitudeT_sub (K.val.trim (fun _ => dirs) (nativePositionSourceDegree_le m))
      (T L) R hR K.val.colors ζ (row U K) (row V K) l]
    rw [← show row U K - row V K = row (U - V) K from congrFun hEq K]
  have hSummable (Y : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure Y.variation] (hY : spatial Y < ⊤) : Summable (contact Y) := by
    have hC : C < ⊤ := by
      unfold C
      finiteness
    exact (tsum_enorm_ne_top_iff_summable_norm.mp
      ((hSum Y).trans_lt (ENNReal.mul_lt_top hC (hTop Y hY))).ne).of_norm
  have hDelta : (∑' K, ‖contact U K - contact V K‖ₑ) ≤ B (U - V) := by
    simp_rw [hContact]
    exact hSum (U - V)
  refine ⟨hSum U, hSum V, hDelta, ?_⟩
  rw [← (hSummable U hU).tsum_sub (hSummable V hV)]
  exact enorm_tsum_le_tsum_enorm.trans hDelta

end TiltedIsing.Impl.Reference.Packet7R1
