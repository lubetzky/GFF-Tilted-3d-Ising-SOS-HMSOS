-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthSuffixMemory
import TiltedIsing.Impl.Reference.PlaneMarkedSuffixContraction
import Mathlib.Tactic

/-! # Propagation of a chronological difference in a common native shell -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On the common suffix, the signed marked difference contracts at
seven eighths. A difference of ordinary inputs forces it in proportion
to the current marked masses. The two birth atoms must agree if this is
the first shell after the birth. -/
theorem selectedPositionPlaneBirthTrackOn_difference_forcedStep_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
      (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I) (χ : Bool) (t k : ℕ),
      let D := packet7C3SelectedChart P i
      ∀ (U V : ∀ j, NativePositionWords (L j).2) (z z' : ℕ → ℂ) (a a' : ℂ),
      let X := nativePositionPlaneBirthTrackOn L D χ t U z a
      let Y := nativePositionPlaneBirthTrackOn L D χ t V z' a'
      let A := nativePositionPlaneBirthLabelsOn L χ t
      let R (n : ℕ) := ((2 : ℝ)^(t+n))⁻¹
      let M (n : ℕ) (m : Fin 2) :=
        nativeJetPlaneFamilyMass (m := m.val) ((A n).2.degree m) κ ρ (R n) (R n) ((A n).2.directions m)
      let E (m : Fin 2) := ∑' l, max
        (nativePositionPlaneLabelMass κ ρ (R k) ((A k).2.directions m l) (X k m l))
        (nativePositionPlaneLabelMass κ ρ (R k) ((A k).2.directions m l) (Y k m l))
      (k = 0 → a = a') →
      z (t+k) = nativeStepRatio D g (t+k) → z' (t+k) = nativeStepRatio D g (t+k) →
      ‖nativeStepRatio D g (t+k)‖ ≤ 1/201 →
      (∀ m l q, ((A k).2.directions m l q).length ≤ 2) →
      (∀ m, M k m (X k m) < ⊤) → (∀ m, M k m (Y k m) < ⊤) →
      ENNReal.ofReal θ * E 0 ≤ 1/2 →
      64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E 0 ≤ 1/100 →
      M (k+1) 1 (X (k+1) 1 - Y (k+1) 1) ≤
      ENNReal.ofReal (decay (7/8)) * M k 1 (X k 1 - Y k 1) +
        256 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ *
          E 1 * M k 0 (X k 0 - Y k 0) := by
  obtain ⟨θ, Γ, cap, hθ, hΓ, hcap, hStep⟩ := selectedPositionPlaneMarkedShell_forcedDecay_of_activity P
  refine ⟨θ, Γ, cap, hθ, hΓ, hcap, ?_⟩
  intro κ ρ hκ hCap hρ hGram hUnary i g L χ t k D U V z z' a a' X Y A R M E hAtom hz hz'
    hRatio hDir hX hY hSmall hConn
  have hRel (l : (A k).1 1) (hl : ¬ NativePositionIrrelevantLabel (A k).2 1 l) :
      X k 1 l = Y k 1 l := by
    cases k with
    | zero =>
      obtain rfl := hAtom rfl
      rfl
    | succ q =>
      exact (nativePositionPlaneBirthTrackOn_marked_succ_eq_zero_of_relevant L D χ t q U z a l hl).trans
        (nativePositionPlaneBirthTrackOn_marked_succ_eq_zero_of_relevant L D χ t q V z' a' l hl).symm
  have h := hStep κ ρ hκ hCap hρ hGram hUnary i g (t+k) hRatio (A k).2
    nativePositionLocalWordLabels (X k) (Y k) (fun _ _ => 0) hDir hX hY hRel hSmall hConn
  have hRadius : R (k+1) = R k / 2 := by
    simp only [R, ← Nat.add_assoc, pow_succ, mul_inv_rev]
    ring
  dsimp only [M, X, Y]
  rw [hRadius, nativePositionPlaneBirthTrackOn_marked_succ_of_ratio L D g χ t k U z a hz,
    nativePositionPlaneBirthTrackOn_marked_succ_of_ratio L D g χ t k V z' a' hz']
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
