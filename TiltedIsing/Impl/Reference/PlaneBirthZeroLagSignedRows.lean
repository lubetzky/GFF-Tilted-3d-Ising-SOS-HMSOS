-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthCarryRow
import Mathlib.Tactic

/-! # Direct carry subtraction on the signed zero-lag rows -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Subtracting the direct carry at zero lag can be done inside the
absolutely summable series by omitting the unique carried row.
The remaining signed rows sum to the normalized birth contact. -/
theorem nativePositionPlaneBirthTrackOn_hasSum_without_directCarry
    (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (t physical : ℕ)
    (U : ∀ j, NativePositionWords (L j).2) (z : ℕ → ℂ) (G : NativePositionShellGeometry)
    (hd : nativeDivisor D g physical ≠ 0) (hd' : nativeDivisor D g (physical+1) ≠ 0) :
    let χ := decide (w = 1)
    let B := (nativePositionPlaneBirthLabelsOn L χ t 0).2
    let Y := nativePositionPlaneBirthTrackOn L D χ t U z (nativeSourceUnitAtomAmplitude D g physical) 0
    let l := nativePositionLocalPairColors χ
    let row := nativePositionPlaneMarkedContactRow B G (nativeDivisor D g physical) Y l
    let out := nativeSourceUnitAtomAmplitude D g (physical+1)
    let trimmed (τ : NativePositionPlaneMarkedContactIndex B) :=
      match τ with
      | .inl (.inl _) => (0 : ℂ)
      | _ => row τ / out
    Summable (fun τ => ‖row τ‖) →
    Summable (fun τ => ‖trimmed τ‖) ∧
      HasSum trimmed
        (nativePositionPlaneMarkedTaylorContactWith B G (nativeDivisor D g physical) Y l / out -
          nativeCarry D physical g) := by
  classical
  intro χ B Y l row out trimmed hrow
  let carryIndex : NativePositionPlaneMarkedContactIndex B := .inl (.inl PUnit.unit)
  have hCarry := nativePositionPlaneBirthTrackOn_carryRow_div_eq L D g w t physical U z G hd hd'
  change row carryIndex / out = nativeCarry D physical g at hCarry
  have hSum := (nativePositionPlaneMarkedContactRow_hasSum_of_summable B G
    (nativeDivisor D g physical) Y l hrow.of_norm).div_const out
  have hTrim (τ : NativePositionPlaneMarkedContactIndex B) :
      trimmed τ = row τ / out - if τ = carryIndex then nativeCarry D physical g else 0 := by
    rcases τ with ((p | p) | p)
    · change PUnit at p
      have hp : p = PUnit.unit := Subsingleton.elim _ _
      subst p
      change 0 = row carryIndex / out - if carryIndex = carryIndex then nativeCarry D physical g else 0
      rw [hCarry, ite_eq_left rfl, sub_self]
    · simp [trimmed, carryIndex]
    · simp [trimmed, carryIndex]
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hrow.div_const ‖out‖)
    intro τ
    rcases τ with ((p | p) | p)
    · simpa only [trimmed, norm_zero] using (div_nonneg (norm_nonneg _) (norm_nonneg out))
    · simp [trimmed]
    · simp [trimmed]
  · rw [funext hTrim]
    exact hSum.sub (hasSum_ite_eq carryIndex (nativeCarry D physical g))

end TiltedIsing.Impl.Reference.Packet7R1
