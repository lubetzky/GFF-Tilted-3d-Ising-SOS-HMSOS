-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusUnaryBudget
public import TiltedIsing.Impl.Reference.NativeSeedProbeMass

/-! # Absolute mass of the tested proper unary contraction -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The native outgoing probe of the proper unary subsets pays the unary
degree reserve on the incoming marked word after field division. -/
theorem routeB_torusUnaryProbe_enorm_le_of_inputMass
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
      ((0 : ℤ), (0 : ℤ)) ∈ GMT20Parameters.irModes (packet7InitialRadius D) L →
      Real.pi / T L ≤ R →
      ∀ {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)), (∀ l, (dirs l).length ≤ 2) →
      ∀ (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure U.variation] (d : ℂ) (a A : ℝ),
        0 < a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      ∀ (w : ℤˣ) (amp : ℂ),
      let row (K : NativePositionProperUnarySubset β) :=
        K.val.coefficient (nativePositionShellGeometryT D g j L) 0 (fun _ => dirs)
          (fun l => ⟨0,l⟩) (fun _ => U) (fun _ => d) 1
      let read (K : NativePositionProperUnarySubset β) :=
        nativeOutgoingProbe D g w L (j+1)
          (nativeSuccessorPairedJetWord (packet7InitialRadius D) L (T L) amp
            K.val.colors (K.val.directions (fun _ => dirs)) (row K))
      let price := 2 * ‖nativeDivisor D g (j+1)‖⁻¹ *
        (packet7InitialRadius D / 2)⁻¹^2 * ‖amp‖⁻¹^2 / a^2
      (∑' K, ‖read K‖ₑ) ≤ ENNReal.ofReal price * ENNReal.ofReal (16*Γ/A^2) *
        nativeJetMass (T L) κ A R R dirs (d^(f/2) • U) := by
  obtain ⟨Γ, κ₀, hΓ, hκ₀, hBudget⟩ :=
    selectedPositionTorusProperUnary_engineeringMass_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ κ hκ hcap hn hπ f hf β dirs hDirs U _ d a A ha hA
    hReserve hGram w amp row read price
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  obtain ⟨hFinite, hE⟩ := hBudget i g j hz hL κ hκ hcap hf β dirs hDirs
    U d a A ha.le hA hReserve hGram
  let Win := ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂U.variation
  let Wout (K : NativePositionProperUnarySubset β) :=
    ENNReal.ofReal ((a * Real.sqrt R)^K.val.degree *
      R^ordinaryJetOrder (K.val.directions (fun _ => dirs))) *
      ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(row K).variation
  have hmass {n : ℕ} (ds : Fin n → List (Fin 2))
      (u : VectorMeasure ((Fin n ⊕ Fin 1) → ℝ × ℝ) ℂ) (ω : ℝ) (hω : 0 ≤ ω) :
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
  have hRead (K : NativePositionProperUnarySubset β) :
      ‖read K‖ₑ ≤ ENNReal.ofReal price * (ENNReal.ofReal R⁻¹ * Wout K) := by
    letI : IsFiniteMeasure (row K).variation := hFinite K
    have h := nativeOutgoingProbe_pairedJetWord_enorm_le_mass D g w L (T L) hn (j+1)
      amp K.val.colors (K.val.directions (fun _ => dirs)) (row K) (T L) κ a R R hκ ha hR hπ
    have hRatio : L / T L = (packet7InitialRadius D / 2)⁻¹ := by
      dsimp only [T]
      rw [div_mul_eq_div_div_swap, div_self hL.ne', one_div]
    rw [hRatio, hmass _ _ _ ha.le] at h
    exact h
  calc
    _ ≤ ∑' K, ENNReal.ofReal price * (ENNReal.ofReal R⁻¹ * Wout K) := ENNReal.tsum_le_tsum hRead
    _ ≤ ENNReal.ofReal price * (ENNReal.ofReal R⁻¹ *
        (Win * ‖d^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^ordinaryJetOrder dirs) *
          ENNReal.ofReal ((16*Γ/A^2)*A^f))) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hE)
    _ = _ := by
      rw [hmass _ _ A hA.le]
      have hcoeff : ENNReal.ofReal ((A * Real.sqrt R)^f * R^ordinaryJetOrder dirs) =
          ENNReal.ofReal (A^f) * ENNReal.ofReal ((Real.sqrt R)^f * R^ordinaryJetOrder dirs) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_pow, mul_assoc]
      simp only [Win, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
        smul_eq_mul, ← enorm_eq_nnnorm, hcoeff]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 16*Γ/A^2)]
      ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
