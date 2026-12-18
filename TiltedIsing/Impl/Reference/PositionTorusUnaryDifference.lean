-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusUnaryBudget
import TiltedIsing.Impl.Reference.PositionTorusHistoryTelescope
import Mathlib.Tactic

/-! # Variation of the signed proper unary torus rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The proper unary difference pays the same degree reserve as a
single input, with only the variation of the signed input difference. -/
theorem selectedPositionTorusProperUnary_trimmedDifferenceMass_of_inputMass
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
      ∀ (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
      (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂U.variation) < ⊤ →
      (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂V.variation) < ⊤ →
      ∀
        (d ζ : ℂ) (ρ A : ℝ), 0 ≤ ρ → 0 < A →
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let row (Y : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
          (l : NativePositionTrimFamilyLabel (fun K : NativePositionProperUnarySubset β =>
            K.val.trim (fun _ => dirs) hm)) :=
        l.1.val.trimmedCoefficient (nativePositionShellGeometryT D g j L)
          (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
          0 (fun _ => dirs) (fun l => ⟨0,l⟩) hm (fun _ => Y) (fun _ => d) 1 ζ l.2
      let trim (K : NativePositionProperUnarySubset β) := K.val.trim (fun _ => dirs) hm
      nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
        (T L) κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
        (row U - row V) ≤
        ENNReal.ofReal (512*Γ/A^2 * nativePositionTorusTrimCost κ) *
        (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2) *
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂((d^(f/2)) • (U-V)).variation) := by
  classical
  obtain ⟨Γ, κ₀, hΓ, hκ₀, hBudget⟩ := selectedPositionTorusProperUnary_trimmedMass_of_inputMass P
  obtain ⟨B, Γ', κ₀', hB, hΓ', hκ₀', hRaw⟩ :=
    selectedPositionTorusRetainedSubset_engineeringMass_of_inputMass P
  refine ⟨Γ, min κ₀ κ₀', hΓ, lt_min hκ₀ hκ₀', ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap f m hf hm β dirs hDirs U V _ _ hU hV
    d ζ ρ A hρ hA hReserve hGram row trim
  have hR : 0 < R := by dsimp [R]; positivity
  have hUniv : (Finset.univ : Finset (Fin (0+1))) = {0} := by decide
  let spatial (Y : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :=
    ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂Y.variation
  let ν (Y : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) (K : NativePositionProperUnarySubset β) :=
    K.val.coefficient (nativePositionShellGeometryT D g j L) 0 (fun _ => dirs)
      (fun l => ⟨0,l⟩) (fun _ => Y) (fun _ => d) 1
  have hFinite (Y : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure Y.variation] (hY : spatial Y < ⊤) (K : NativePositionProperUnarySubset β) :
      IsFiniteMeasure (ν Y K).variation ∧
        (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂(ν Y K).variation) < ⊤ := by
    letI : ∀ _ : Fin 1, IsFiniteMeasure Y.variation := fun _ => inferInstance
    have h := (hRaw i g j hz hL κ hκ.le ((le_min_iff.mp hcap).2) K.val 0
      (fun _ => dirs) (fun _ => hDirs) (fun _ => hf) (fun (l : Fin m) => ⟨0,l⟩)
      (fun _ => d) 1 1 zero_le_one).1 (fun _ => Y)
    refine ⟨h.1, ?_⟩
    have hTop := h.2
    simp only [one_mul, one_pow, hUniv, Finset.prod_singleton] at hTop
    have hMass := hTop.trans_lt (ENNReal.mul_lt_top hY
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
        (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)))
    refine ENNReal.lt_top_of_mul_ne_top_right hMass.ne (ENNReal.ofReal_ne_zero_iff.mpr ?_)
    change 0 < (Real.sqrt R) ^ K.val.degree * R ^ ordinaryJetOrder (K.val.directions (fun _ => dirs))
    positivity
  letI : ∀ _ : Fin 1, IsFiniteMeasure U.variation := fun _ => inferInstance
  letI : ∀ _ : Fin 1, IsFiniteMeasure V.variation := fun _ => inferInstance
  haveI : IsFiniteMeasure (U - V).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hCoeff (K : NativePositionProperUnarySubset β) : ν (U-V) K = ν U K - ν V K := by
    have h := K.val.coefficientT_sub_eq_sum D g j hL 0 (fun _ => dirs)
      (fun (l : Fin m) => ⟨0,l⟩) (fun _ => U) (fun _ => V) (fun _ => d) 1
    dsimp only at h
    have hZero (k : Fin (0+1)) : k = 0 := Fin.ext (by omega)
    simpa only [ν, hUniv, Finset.sum_singleton, hZero, ite_true] using h.symm
  have hEq : row U - row V = row (U-V) := by
    funext l
    haveI := (hFinite U hU l.1).1
    haveI := (hFinite V hV l.1).1
    change _ = ζ⁻¹ ^ (l.1.val.degree / 2) •
      (trim l.1).measure (nativePositionTrimGeometryT (T L) R hR) (ν (U-V) l.1) l.2
    rw [hCoeff, (trim l.1).torus_measure_sub_of_weighted (T L) κ R hR hκ
      (ν U l.1) (ν V l.1) (hFinite U hU l.1).2 (hFinite V hV l.1).2, smul_sub]
    rfl
  rw [hEq]
  exact hBudget i g j hz hL κ hκ (le_min_iff.mp hcap).1 hf hm β dirs hDirs (U-V) d ζ ρ A
    hρ hA hReserve hGram

end TiltedIsing.Impl.Reference.Packet7R1
