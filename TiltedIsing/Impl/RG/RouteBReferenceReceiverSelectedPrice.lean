-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceiverPreparedRows
import TiltedIsing.Impl.RG.RouteBReferenceLocalizedContactPrice
import TiltedIsing.Impl.Reference.JointStepGuards

/-! # Absolute rows at the prepared-state prices -/

public section

open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

/-- A prescribed quartic bound prices the ordinary contact at every shell.
The receiver uses the supplied prepared state at the resulting prices. -/
theorem routeB_receiverAbsoluteRows_of_preparedActivity_and_quarticBound
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ cap > 0, ∀ (k ρ C L : ℝ), 0 < k → k ≤ cap →
    32 * Real.sqrt (384 / Real.pi^2) ≤ ρ / 16 → 0 ≤ C → 0 ≤ L →
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
      (c : Fin 3 → Bool → ℂ) (T : State), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let E (j m : ℕ) := ∑' f, ∑' z : ReceiverLegs f × (Fin m → Fin 3),
        boundedSourceInputActivity 2 k ρ 1 j (prepared D g j (T j)) ⟨f,m,z⟩
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      (∀ j, ‖packet7C3ComplexQuartic D j g‖ ≤ L * ‖g‖) →
      (∀ j, E j 0 ≤ ENNReal.ofReal (C*‖g‖)) →
      (∀ j m, 0 < m → m ≤ 2 → E j m < ⊤) →
      absoluteRowsTaylorLocalized D g (k / Real.sqrt 2) (fun j => receiverWords D g c j (T j)) := by
  obtain ⟨B, κ₀, hB, hκ₀, H⟩ := routeB_receiverAbsoluteRows_of_preparedActivity_and_ordinaryContact P
  have h₂ : 0 < Real.sqrt 2 := by positivity
  refine ⟨Real.sqrt 2 * κ₀, mul_pos h₂ hκ₀, ?_⟩
  intro k ρ C L hk hcap hρ hC hL
  let κ := k / Real.sqrt 2
  let A := ρ / 16
  let Q := (2*A)^4 * (L / s.val^2)
  let N := 2 * B * (128 * nativePositionPlaneTrimConstant k * C + Q)
  have hQ : 0 ≤ Q := mul_nonneg (by positivity) (div_nonneg hL (by positivity))
  have hN : 0 ≤ N := by
    have := nativePositionPlaneTrimConstant_nonneg k
    positivity
  refine ⟨1 / (N + 1), by positivity, ?_⟩
  intro i g c T hg D E hz hQuart hOrd hSrc
  have hk' : Real.sqrt 2 * κ = k := by dsimp [κ]; field_simp
  have hA' : 8 * (2 * A) = ρ := by dsimp [A]; ring
  have hSmall : N * ‖g‖ < 1 := by
    have h := (lt_div_iff₀ (show 0 < N + 1 by positivity)).mp hg
    nlinarith [norm_nonneg g]
  refine H i g κ A C Q c T (div_pos hk h₂) ?_ hρ hC hQ hz ?_ ?_ ?_ ?_
  · apply (div_le_iff₀ h₂).2
    simpa only [mul_comm κ₀] using hcap
  · rw [hk']
    convert hSmall using 1
    dsimp [N]
    ring
  · simpa only [hk', hA'] using hOrd
  · simpa only [hk', hA'] using hSrc
  · intro j
    have he (f : ℕ) (β : ReceiverLegs f) (col : Fin 0 → Fin 3) :
        receiverContact D g c j f 0 β col = receiverContact D g 0 j f 0 β col := by
      rcases f with _ | _ | _ | _ | _ | f <;> rfl
    change (∑' f, ∑' z : ReceiverLegs f × (Fin 0 → Fin 3),
      boundedSourceInputActivity 2 κ (2*A) 1 j (receiverContact D g c j) ⟨f,0,z⟩) ≤ _
    have hContact (f : ℕ) (z : ReceiverLegs f × (Fin 0 → Fin 3)) :
        boundedSourceInputActivity 2 κ (2*A) 1 j (receiverContact D g c j) ⟨f,0,z⟩ =
          boundedSourceInputActivity 2 κ (2*A) 1 j (receiverContact D g 0 j) ⟨f,0,z⟩ := by
      simp only [boundedSourceInputActivity, he]
    simp only [hContact, packet9RouteB_receiverOrdinaryContact_degreeSum]
    have hQuart' := selected_quartic_div_sqrtDisc_sq_le P i (g := (g : ℂ)) hL j
      (by simpa only [Complex.norm_real] using hQuart j)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*A)^4)]
    apply ENNReal.ofReal_le_ofReal
    unfold Q
    rw [mul_assoc]
    simpa only [Complex.norm_real] using
      mul_le_mul_of_nonneg_left hQuart' (show 0 ≤ (2*A)^4 by positivity)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
