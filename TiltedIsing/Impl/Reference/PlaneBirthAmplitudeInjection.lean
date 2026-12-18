-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthInitialDifferenceMass
public import TiltedIsing.Impl.Reference.PlaneBirthSuffixMemory
import TiltedIsing.Impl.Reference.PlaneMarkedFirstCommonStep
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

/-! # Propagation of a changed birth amplitude through its first shell -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- When the birth amplitudes differ at a fixed native entry, the first
shell pays the exact pair-atom difference, including its relevant part. -/
theorem selectedPositionPlaneBirthTrackOn_firstMarkedDifference_le_of_amplitude
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
    ∀ i (g : ℂ) (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (χ : Bool) (t : ℕ) (U : ∀ j, NativePositionWords (L j).2) (z : ℕ → ℂ) (a a' : ℂ),
      let D := packet7C3SelectedChart P i
      let R (k : ℕ) : ℝ := ((2 : ℝ)^(t+k))⁻¹
      let B (k : ℕ) := (nativePositionPlaneBirthLabelsOn L χ t k).2
      let X := nativePositionPlaneBirthTrackOn L D χ t U z a
      let Y := nativePositionPlaneBirthTrackOn L D χ t U z a'
      let M (k : ℕ) (m : Fin 2) :=
        nativeJetPlaneFamilyMass (m := m.val) ((B k).degree m) κ ρ (R k) (R k) ((B k).directions m)
      let T := ENNReal.ofReal (nativePositionPlaneTrimConstant κ)
      z t = nativeStepRatio D g t → ‖nativeStepRatio D g t‖ ≤ 1/201 →
      (∀ m l q, ((B 0).directions m l q).length ≤ 2) →
      (∀ m, M 0 m (X 0 m) < ⊤ ∧ M 0 m (Y 0 m) < ⊤) →
      ENNReal.ofReal θ * M 0 0 (X 0 0) ≤ 1/2 →
      64*T*ENNReal.ofReal θ*M 0 0 (X 0 0) ≤ 1/100 →
      M 1 1 (X 1 1 - Y 1 1) ≤
        ((3/5 : ℝ≥0∞) + 1/100 + 1/100 + 32*T) * (ENNReal.ofReal (ρ^2) * ‖a-a'‖ₑ) := by
  obtain ⟨θ, Γ, cap, hθ, hΓ, hcap, hStep⟩ :=
    selectedPositionPlaneMarkedShell_differenceMass_le_of_weighted P
  refine ⟨θ, Γ, cap, hθ, hΓ, hcap, ?_⟩
  intro κ ρ hκ hκcap hρ hGram hUnary i g L χ t U z a a' D R B X Y M T hz hRatio
    hDirs hFin hAct hSmall
  have hR : 0 < R 0 := by dsimp [R]; positivity
  have hWin (V : NativePositionWords (B 0)) (hV : ∀ m, M 0 m (V m) < ⊤) (m) (l) :=
    nativePositionPlane_integral_lt_top_of_mass (B 0) κ ρ (R 0) hρ hR m V
      (by rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]; exact hV m) l
  have hOrd : X 0 0 = Y 0 0 := rfl
  have hZero : M 0 0 (X 0 0 - Y 0 0) = 0 := by
    simp only [hOrd, sub_self, M, nativeJetPlaneFamilyMass, Pi.zero_apply,
      VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero, tsum_zero]
  have hAtom := nativePositionPlaneBirthTrackOn_initialMarkedDifferenceMass L D χ t
    U U z z a a' κ ρ (R 0) hR
  change M 0 1 (X 0 1 - Y 0 1) = _ at hAtom
  have hRel : nativePositionPlaneRelevantMass (B 0) κ ρ (R 0) 1 (X 0 - Y 0) ≤
      M 0 1 (X 0 1 - Y 0 1) := by
    rw [show X 0 1 - Y 0 1 = (X 0 - Y 0) 1 by rfl]
    unfold M
    rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact le_add_self
  have h := hStep i g t (hRatio.trans (by norm_num))
    (nativeDivisor_inv_norm_le_of_smallStepRatio D g t hRatio) κ hκ hκcap ρ hρ hGram
    (B 0) nativePositionLocalWordLabels (X 0) (Y 0) (fun _ _ => 0)
    hDirs (hWin _ fun m => (hFin m).1) (hWin _ fun m => (hFin m).2)
  have hAct' : ENNReal.ofReal θ * (∑' l, max
      (nativePositionPlaneLabelMass κ ρ (R 0) ((B 0).directions 0 l) (X 0 0 l))
      (nativePositionPlaneLabelMass κ ρ (R 0) ((B 0).directions 0 l) (Y 0 0 l))) =
      ENNReal.ofReal θ * M 0 0 (X 0 0) := by
    simp only [hOrd, max_self, M, nativeJetPlaneFamilyMass, nativePositionPlaneLabelMass]
  have hAct'' := h (hAct'.symm ▸ hAct)
  have hR' : R 1 = R 0 / 2 := by simp only [R, Nat.add_zero, pow_succ, mul_inv_rev]; ring
  have hz' : z (t+0) = nativeStepRatio D g (t+0) := hz
  dsimp only [M, X, Y]
  rw [hR', nativePositionPlaneBirthTrackOn_marked_succ_of_ratio L D g χ t 0 U z a hz',
    nativePositionPlaneBirthTrackOn_marked_succ_of_ratio L D g χ t 0 U z a' hz']
  refine hAct''.trans ?_
  simp only [← hOrd, max_self, nativePositionPlaneLabelMass]
  change (((3/5 : ℝ≥0∞) + ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) +
      64*T*ENNReal.ofReal θ*M 0 0 (X 0 0)) * M 0 1 (X 0 1 - Y 0 1) + _ * M 0 0 (X 0 0 - Y 0 0) +
      32*T*nativePositionPlaneRelevantMass (B 0) κ ρ (R 0) 1 (X 0 - Y 0)) ≤ _
  rw [hZero, mul_zero, add_zero, ← hAtom]
  let Δ := M 0 1 (X 0 1 - Y 0 1)
  calc
    _ ≤ ((3/5 : ℝ≥0∞) + 1/100 + 1/100)*Δ + 32*T*Δ :=
      add_le_add (mul_le_mul' (add_le_add (add_le_add le_rfl hUnary) hSmall) le_rfl)
        (mul_le_mul' le_rfl hRel)
    _ = _ := (add_mul _ _ _).symm

end TiltedIsing.Impl.Reference.Packet7R1
