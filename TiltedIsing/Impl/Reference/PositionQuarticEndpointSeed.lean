-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import all TiltedIsing.Impl.Reference.PositionPlaneKineticDecay
import Mathlib.Tactic

/-! # Size of the prepared ordinary difference after the first shell -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The two first-shell outputs prescribe identical relevant contacts, so
the difference is paid by the irrelevant output sizes of the two seeds.
This bounds the start of the contracting difference without a bound on
the running quartic at depth one. -/
theorem selectedPositionPlaneTrack_firstDifferenceMass_le_of_seedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (seed pure : NativePositionWords base.2) (M : ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let out := (nativePositionTrackLabels base 1).2
      let U := nativePositionPlaneTrack base D g w 0 seed 1
      let V := nativePositionPlaneTrack base D g w 0 pure 1
      let mass (Y : NativePositionWords base.2) :=
        nativeJetPlaneFamilyMass (base.2.degree 0) κ ρ 1 1 (base.2.directions 0) (Y 0)
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      ‖nativeStepRatio D g 0‖ ≤ 1/2 →
      ‖((packet7C3NativeOrdinaryHistory D g).normalization 0)⁻¹‖ ≤ 17/16 →
      M < ⊤ → ENNReal.ofReal θ * M ≤ 1/2 →
      mass seed ≤ M → mass pure ≤ M →
      nativeJetPlaneFamilyMass (out.degree 0) κ ρ (1/2) (1/2) (out.directions 0)
        (U 0 - V 0) ≤ ENNReal.ofReal C * M := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedPositionPlaneShell_ordinaryRemainder_step P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ hκ hcap ρ hρ hΓρ
  let T := nativePositionPlaneTrimConstant κ
  let A := 512*Γ/ρ^2 * T
  let c := 3/5 + 64*T + A
  have hT : 0 ≤ T := nativePositionPlaneTrimConstant_nonneg κ
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨2*c, by positivity, ?_⟩
  intro i g w base seed pure M D out U V mass hDirs hz hζ hM hSmall hSeed hPure
  have hBound (Y : NativePositionWords base.2) (hY : mass Y ≤ M) :
      nativePositionPlaneIrrelevantMass out κ ρ (1/2) 0
        (nativePositionPlaneTrack base D g w 0 Y 1) ≤ ENNReal.ofReal c * M := by
    let X := nativePositionPlaneIrrelevantMass base.2 κ ρ 1 0 Y
    let L := nativePositionPlaneRelevantMass base.2 κ ρ 1 0 Y
    have hMass : mass Y = X + L := nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant _ _ _ _ _ _
    have hXY : X + L ≤ M := hMass ▸ hY
    have hWin := nativePositionPlane_integral_lt_top_of_mass base.2 κ ρ 1 hρ zero_lt_one 0 Y
      (hXY.trans_lt hM)
    have h := hStep i g 0 hz hζ κ hκ hcap ρ hρ hΓρ base.2 Y
      (nativePositionPrescribedContacts D g w 1) hDirs
      (by simpa only [pow_zero, inv_one] using hWin)
      (by simpa only [pow_zero, inv_one] using (mul_le_mul' le_rfl hXY).trans hSmall)
    have he : ENNReal.ofReal θ * M ^ 2 ≤ (1/2 : ℝ≥0∞) * M := by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul' hSmall le_rfl
    have hCr : (64 : ℝ≥0∞) * ENNReal.ofReal T * (1/2) = 32 * ENNReal.ofReal T := by
      rw [mul_right_comm]
      have heq : (64 : ℝ≥0∞) * (1/2) = 32 := by
        rw [← ENNReal.ofReal_ofNat 64, ← ENNReal.ofReal_ofNat 32,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [heq]
    have hConst : ENNReal.ofReal c =
        (3/5 : ℝ≥0∞) + 32 * ENNReal.ofReal T + ENNReal.ofReal A + 32 * ENNReal.ofReal T := by
      have heq : c = (3/5 : ℝ) + 32*T + A + 32*T := by dsimp [c]; ring
      rw [heq, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) hA, ENNReal.ofReal_add (by norm_num) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 5)]
      norm_num
    have hIrr : nativePositionPlaneIrrelevantMass out κ ρ (1/2) 0
        (nativePositionPlaneTrack base D g w 0 Y 1) ≤
        (3/5 : ℝ≥0∞) * X + 32 * ENNReal.ofReal T * L +
        ENNReal.ofReal A * (X+L) + 64 * ENNReal.ofReal T * ENNReal.ofReal θ * (X+L)^2 := by
      simpa only [out, D, nativePositionPlaneTrack, nativePositionTrackLabels, Nat.zero_add,
        pow_zero, inv_one] using h.1
    rw [hConst, add_mul, add_mul, add_mul]
    refine hIrr.trans (add_le_add (add_le_add
      (add_le_add (mul_le_mul' le_rfl (le_self_add.trans hXY))
        (mul_le_mul' le_rfl (le_add_self.trans hXY))) (mul_le_mul' le_rfl hXY)) ?_)
    rw [mul_assoc (64 * ENNReal.ofReal T)]
    exact (mul_le_mul' le_rfl ((mul_le_mul' le_rfl (pow_le_pow_left' hXY 2)).trans he)).trans_eq
      (by rw [← mul_assoc, hCr])
  have hSame (l) (hl : ¬ NativePositionIrrelevantLabel out 0 l) : U 0 l = V 0 l :=
    nativePositionShellRowsP_eq_on_relevant base.2 nativePositionLocalWordLabels D g 0
      seed pure (nativePositionPrescribedContacts D g w 1) 0 l hl
  have hUV : nativeJetPlaneFamilyMass (out.degree 0) κ ρ (1/2) (1/2) (out.directions 0)
      (U 0 - V 0) ≤ nativePositionPlaneIrrelevantMass out κ ρ (1/2) 0 U +
        nativePositionPlaneIrrelevantMass out κ ρ (1/2) 0 V := by
    unfold nativeJetPlaneFamilyMass nativePositionPlaneIrrelevantMass
    rw [← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro l
    by_cases hl : NativePositionIrrelevantLabel out 0 l
    · simp only [if_pos hl, Pi.sub_apply]
      exact planeLabelMass_sub_le κ ρ (1/2) (out.directions 0 l) (U 0 l) (V 0 l)
    · simp [hl, hSame l hl]
  refine hUV.trans ((add_le_add (hBound seed hSeed) (hBound pure hPure)).trans_eq ?_)
  rw [← add_mul, ← two_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end TiltedIsing.Impl.Reference.Packet7R1
