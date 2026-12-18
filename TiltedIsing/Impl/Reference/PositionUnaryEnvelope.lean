-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusUnaryBudget
public import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import Mathlib.Tactic

/-! # A plane-mass envelope for the proper unary Wick comparison -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- For a fixed incoming plane word, the unary branch comparison pays
the same incoming engineering weight at every period. -/
theorem selectedPositionProperUnary_differenceMass_le_planeEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D/2)*L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {f m : ℕ}, Even f → 0 < f → ∀ hm : m ≤ 1,
      ∀ (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2)),
        (∀ l, (dirs l).length ≤ 2) →
      ∀ (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure V.variation]
        (d ζ : ℂ) (ρ A : ℝ), 0 ≤ ρ → 0 < A →
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + A/4 ≤ A → Γ ≤ (A/4)^2 →
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂V.variation) < ⊤ →
      let trim (K : NativePositionProperUnarySubset β) := K.val.trim (fun _ => dirs) hm
      let C := ENNReal.ofReal (512*Γ/A^2 * nativePositionTorusTrimCost κ) +
        ENNReal.ofReal (512*Γ/A^2 *
          (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2))
      nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
        (T L) κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
        (fun l => l.1.val.trimmedCoefficient (nativePositionShellGeometryT D g j L)
          (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
          0 (fun _ => dirs) (fun l => ⟨0,l⟩) hm (fun _ => V) (fun _ => d) 1 ζ l.2 -
            l.1.val.trimmedCoefficient (nativePositionShellGeometryP D g j)
              nativePositionTrimGeometryP 0 (fun _ => dirs) (fun l => ⟨0,l⟩) hm
              (fun _ => V) (fun _ => d) 1 ζ l.2) ≤
        C * (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂((d^(f/2)) • V).variation) := by
  obtain ⟨ΓT, κT, hΓT, hκT, hTorus⟩ := selectedPositionTorusProperUnary_trimmedMass_of_inputMass P
  obtain ⟨ΓP, κP, hΓP, hκP, hPlane⟩ :=
    selectedPositionPlaneProperUnary_trimmedMass_at_degreeReserve_of_inputMass P
  let Γ := max ΓT ΓP
  refine ⟨Γ, min κT κP, hΓT.trans (le_max_left _ _), lt_min hκT hκP, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hCap f m hEven hf hm β dirs hDirs V _ d ζ ρ A
    hρ hA hRes hGram hV trim C
  let F := fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree
  let ds := fun l : NativePositionTrimFamilyLabel trim => (trim l.1).directions l.2
  let U (l : NativePositionTrimFamilyLabel trim) :=
    l.1.val.trimmedCoefficient (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
      0 (fun _ => dirs) (fun l => ⟨0,l⟩) hm (fun _ => V) (fun _ => d) 1 ζ l.2
  let B (l : NativePositionTrimFamilyLabel trim) :=
    l.1.val.trimmedCoefficient (nativePositionShellGeometryP D g j)
      nativePositionTrimGeometryP 0 (fun _ => dirs) (fun l => ⟨0,l⟩) hm
      (fun _ => V) (fun _ => d) 1 ζ l.2
  let CT := nativePositionTorusTrimCost κ
  let CP := 1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2
  let E := ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2) *
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂((d^(f/2)) • V).variation
  have hCT : 0 ≤ CT := by
    dsimp [CT, nativePositionTorusTrimCost]
    positivity
  have hCP : 0 ≤ CP := by
    dsimp [CP, nativePositionPlaneTrimCost]
    positivity
  let ET := ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2) *
    ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂((d^(f/2)) • V).variation
  have hT₀ : nativeJetFamilyMass F (T L) κ ρ (R/2) (R/2) ds U ≤
      ENNReal.ofReal (512*ΓT/A^2*CT) * ET :=
    hTorus i g j hz hL κ hκ (hCap.trans (min_le_left _ _)) hEven hm β dirs
      hDirs V d ζ ρ A hρ hA hRes ((le_max_left ΓT ΓP).trans hGram)
  have hP₀ : nativeJetPlaneFamilyMass F κ ρ (R/2) (R/2) ds B ≤
      ENNReal.ofReal (512*ΓP/A^2*CP) * E :=
    hPlane i g j hz κ hκ (hCap.trans (min_le_right _ _)) hEven hf hm β dirs hDirs V d ζ
      ρ A hρ hA hRes ((le_max_right ΓT ΓP).trans hGram) hV
  have hProj : ET ≤ E := by
    let : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, hf⟩⟩
    exact mul_le_mul' le_rfl (lintegral_mono fun x =>
      referencePlanar_torusSteinerWeight_le_planar (R*T L) κ hκ.le (R • x))
  have hConst {G X : ℝ} (hG : G ≤ Γ) (hX : 0 ≤ X) :
      ENNReal.ofReal (512*G/A^2*X) ≤ ENNReal.ofReal (512*Γ/A^2*X) := by
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have hU := hT₀.trans (mul_le_mul' (hConst (le_max_left ΓT ΓP) hCT) hProj)
  have hB₀ := nativeJetFamilyMassAt_le_plane F (fun l => ⟨.inl ⟨0, l.1.val.degree_pos⟩⟩)
    (T L) κ ρ (R/2) (R/2) hκ.le ds B
  rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (R/2)*T L)] at hB₀
  have hB := hB₀.trans (hP₀.trans (mul_le_mul' (hConst (le_max_right ΓT ΓP) hCP) le_rfl))
  change nativeJetFamilyMass F (T L) κ ρ (R/2) (R/2) ds (U-B) ≤ C * E
  have hDiff : nativeJetFamilyMass F (T L) κ ρ (R/2) (R/2) ds (U-B) ≤
      nativeJetFamilyMass F (T L) κ ρ (R/2) (R/2) ds U +
        nativeJetFamilyMass F (T L) κ ρ (R/2) (R/2) ds B := by
    unfold nativeJetFamilyMass
    rw [← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro a
    unfold nativeJetMass
    rw [← mul_add, ← lintegral_add_measure]
    exact mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_sub_le le_rfl)
  have hFactor :
      ENNReal.ofReal (512*Γ/A^2*CT) * E + ENNReal.ofReal (512*Γ/A^2*CP) * E = C * E := by
    rw [← add_mul]
  exact hDiff.trans ((add_le_add hU hB).trans_eq hFactor)

end TiltedIsing.Impl.Reference.Packet7R1
