-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedContactMassBound
import Mathlib.Tactic

/-! # Summability of terminal carry, unary, and connected coefficients -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The actual plane terminal contact has an absolutely summable signed expansion
under finite incoming marked mass and the ordinary activity guard. -/
theorem selectedPositionPlaneMarkedContactRow_summable_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (a A : ℝ), 0 < a → 0 < A →
        a + A/4 ≤ A → Γ ≤ (A/4)^2 → a + 4*Real.sqrt Γ ≤ A →
        (∀ m l k, (labels.directions m l k).length ≤ 2) →
        (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
        let d := (nativeDivisor D g j)⁻¹
        let E := nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (U 0)
        let M := nativeJetPlaneFamilyMass (labels.degree 1) κ A R R (labels.directions 1)
          (fun l => d^(labels.degree 1 l/2) • U 1 l)
        E < ⊤ → M < ⊤ → ENNReal.ofReal θ * E ≤ 1/2 →
        ∀ l : NativePositionLocalLabel 1,
        Summable (fun τ => ‖nativePositionPlaneMarkedContactRow labels
          (nativePositionShellGeometryP D g j) (nativeDivisor D g j) U l τ‖) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hMass⟩ :=
    selectedPositionPlaneMarkedContactRow_enorm_tsum_le_of_activity P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hκcap I labels U a A ha hA hReserve hGram hReserveC hDirs hWin
    d E M _ hM hsmall l
  have h := hMass i g j hz κ hκ hκcap labels U a A ha hA hReserve hGram hReserveC hDirs hWin hsmall l
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  exact (h.trans_lt (ENNReal.mul_lt_top (by finiteness) hM)).ne

end TiltedIsing.Impl.Reference.Packet7R1
