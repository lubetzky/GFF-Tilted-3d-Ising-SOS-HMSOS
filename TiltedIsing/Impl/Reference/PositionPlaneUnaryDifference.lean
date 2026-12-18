-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import TiltedIsing.Impl.Reference.PositionPlaneTrimmedTelescope
import Mathlib.Tactic

/-! # The ordinary-history difference in the plane proper unary shell -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- For the proper unary plane branches at common ratios, the existing
degree reserve applies to the signed difference of the incoming words. -/
theorem selectedPositionPlaneProperUnary_trimmedDifferenceMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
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
        l.1.val.trimmedCoefficient (nativePositionShellGeometryP D g j)
          nativePositionTrimGeometryP 0 (fun _ => dirs) (fun l => ⟨0,l⟩) hm
          (fun _ => Y) (fun _ => d) 1 ζ l.2
      nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
        κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
        (row U - row V) ≤
        ENNReal.ofReal (512*Γ/A^2 * (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
        (ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs+m) / R^2) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂((d^(f/2)) • (U - V)).variation) := by
  classical
  obtain ⟨Γ, κ₁, hΓ, hκ₁, hBound⟩ :=
    selectedPositionPlaneProperUnary_trimmedMass_at_degreeReserve_of_inputMass P
  obtain ⟨κ₂, hκ₂, hTel⟩ := selectedPositionPlaneRetainedSubset_trimmedCoefficient_sub_eq_sum P
  refine ⟨Γ, min κ₁ κ₂, hΓ, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j D R hz κ hκ hcap f m hf hpos hm β dirs hDirs U V _ _ d ζ ρ A
    hρ hA hReserve hGram hU hV trim row
  have hUV : (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U - V).variation) < ⊤ := by
    refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_lt ?_
    rw [lintegral_add_measure]
    exact ENNReal.add_lt_top.mpr ⟨hU, hV⟩
  have hRow : row U - row V = row (U - V) := by
    funext l
    have h := hTel i g j hz κ hκ (hcap.trans (min_le_right _ _)) l.1.val 0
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
  exact hBound i g j hz κ hκ (hcap.trans (min_le_left _ _)) hf hpos hm β dirs hDirs
    (U - V) d ζ ρ A hρ hA hReserve hGram hUV

end TiltedIsing.Impl.Reference.Packet7R1
