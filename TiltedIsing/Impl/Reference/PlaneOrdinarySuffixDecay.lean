-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneOrdinarySuffixMemory
import TiltedIsing.Impl.Reference.PlaneOrdinaryChangedContactStep
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

/-! # Propagation of the boundary and ordinary entry changes -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A boundary difference or a changed calendar entry is followed by
one common shell that pays for its relevant contacts. The remaining
common native suffix propagates the difference at the seven-eighths rate. -/
theorem selectedPositionPlanePrescribedTrack_ordinaryDifference_le_of_commonSuffix
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
        (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (k₀ : ℕ),
      let D := packet7C3SelectedChart P i
      ∀ (U V : NativePositionWords base.2)
        (z z' : ℕ → ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ)),
      let X := nativePositionPlanePrescribedTrack base D 0 U z
      let Y := nativePositionPlanePrescribedTrack base D 0 V z'
      let A := nativePositionTrackLabels base
      let R (k : ℕ) : ℝ := ((2 : ℝ)^k)⁻¹
      let M (k : ℕ) (m : Fin 2) :=
        nativeJetPlaneFamilyMass (m := m.val) ((A k).2.degree m) κ ρ (R k) (R k) ((A k).2.directions m)
      let Δ (k : ℕ) := M k 0 (X k 0 - Y k 0)
      let E (k : ℕ) := ∑' l, max
        (nativePositionPlaneLabelMass κ ρ (R k) ((A k).2.directions 0 l) (X k 0 l))
        (nativePositionPlaneLabelMass κ ρ (R k) ((A k).2.directions 0 l) (Y k 0 l))
      let T := ENNReal.ofReal (nativePositionPlaneTrimConstant κ)
      (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) →
      (∀ k ≥ k₀, ∃ a, z k = (nativeStepRatio D g k, nativeDivisor D g (k+1), a) ∧ z' k = z k) →
      (∀ k m l p, ((A k).2.directions m l p).length ≤ 2) →
      (∀ k ≥ k₀, ∀ m, M k m (X k m) < ⊤ ∧ M k m (Y k m) < ⊤) →
      (∀ k ≥ k₀, ENNReal.ofReal θ * E k ≤ 1/2 ∧ 320 * T * ENNReal.ofReal θ * E k ≤ 1/100) →
      ∀ n, Δ (k₀+1+n) ≤ ENNReal.ofReal (decay (7/8))^n *
        (((3/5 : ℝ≥0∞) + 1/100 + 1/100) + 32*T) * Δ k₀ := by
  obtain ⟨θ₀, Γ₀, cap₀, hθ₀, hΓ₀, hcap₀, hFirst⟩ :=
    selectedPositionPlaneOrdinaryShell_differenceMass_le_of_weighted P
  obtain ⟨θ₁, Γ₁, cap₁, hθ₁, _, hcap₁, hStep⟩ :=
    selectedPositionPlanePrescribedTrack_ordinaryDifference_succ_le P
  refine ⟨max θ₀ θ₁, max Γ₀ Γ₁, min cap₀ cap₁, hθ₀.trans_le (le_max_left ..),
    hΓ₀.trans (le_max_left ..), lt_min hcap₀ hcap₁, ?_⟩
  intro κ ρ hκ hcap hρ hGram hUnary i g base k₀ D U V z z' X Y A R M Δ E T
    hz hSchedule hDirs hFinite hAct n
  have hGram' (Γ : ℝ) (hΓ : Γ ≤ max Γ₀ Γ₁) : 16*Real.sqrt Γ ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓ) (by norm_num)).trans hGram
  have hUnary' (Γ : ℝ) (hΓ : Γ ≤ max Γ₀ Γ₁) :
      ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ (by norm_num)) (sq_nonneg ρ))
      (nativePositionPlaneTrimConstant_nonneg κ))).trans hUnary
  have hAct' (θ : ℝ) (hθ : θ ≤ max θ₀ θ₁) (k : ℕ) (hk : k₀ ≤ k) :
      ENNReal.ofReal θ * E k ≤ 1/2 ∧ 320 * T * ENNReal.ofReal θ * E k ≤ 1/100 := by
    refine ⟨(mul_le_mul' (ENNReal.ofReal_le_ofReal hθ) le_rfl).trans (hAct k hk).1, ?_⟩
    exact (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hθ)) le_rfl).trans (hAct k hk).2
  have hSeed : Δ (k₀+1) ≤ (((3/5 : ℝ≥0∞) + 1/100 + 1/100) + 32*T) * Δ k₀ := by
    obtain ⟨a, ha, ha'⟩ := hSchedule k₀ le_rfl
    have hR : 0 < R k₀ := by dsimp [R]; positivity
    have hWin (B : NativePositionWords (A k₀).2) (hB : ∀ m, M k₀ m (B m) < ⊤) (m) (l) :
        (∫⁻ x, referencePlanar_steinerWeight κ (R k₀ • x) ∂(B m l).variation) < ⊤ :=
      nativePositionPlane_integral_lt_top_of_mass (A k₀).2 κ ρ (R k₀) hρ hR m B
        (by rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]; exact hB m) l
    have h := hFirst i g k₀ ((hz k₀).trans (by norm_num))
      (nativeDivisor_inv_norm_le_of_smallStepRatio D g (k₀+1) (hz (k₀+1)))
      κ hκ (hcap.trans (min_le_left ..)) ρ hρ (hGram' Γ₀ (le_max_left ..))
      (A k₀).2 nativePositionLocalWordLabels (X k₀) (Y k₀) a (hDirs k₀)
      (hWin _ fun m => (hFinite k₀ le_rfl m).1) (hWin _ fun m => (hFinite k₀ le_rfl m).2)
      (hAct' θ₀ (le_max_left ..) k₀ le_rfl).1
    have hRel : nativePositionPlaneRelevantMass (A k₀).2 κ ρ (R k₀) 0 (X k₀-Y k₀) ≤ Δ k₀ := by
      change _ ≤ M k₀ 0 ((X k₀-Y k₀) 0)
      rw [show M k₀ 0 ((X k₀-Y k₀) 0) = _ from
        nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant _ _ _ _ _ _]
      exact (zero_add _).symm.le.trans (add_le_add zero_le le_rfl)
    have hRad : R (k₀+1) = R k₀/2 := by simp only [R, pow_succ, mul_inv_rev]; ring
    have hX : X (k₀+1) =
        nativePositionShellRowsP (A k₀).2 nativePositionLocalWordLabels D g k₀ (X k₀) a := by
      change nativePositionPlanePrescribedTrack base D 0 U z (k₀+1) = _
      rw [nativePositionPlanePrescribedTrack, ha]
      simp only [Nat.zero_add, Prod.fst, Prod.snd, nativePositionShellRowsP, nativePositionPlaneOutputDivisor_eq]
      rfl
    have hY : Y (k₀+1) =
        nativePositionShellRowsP (A k₀).2 nativePositionLocalWordLabels D g k₀ (Y k₀) a := by
      change nativePositionPlanePrescribedTrack base D 0 V z' (k₀+1) = _
      rw [nativePositionPlanePrescribedTrack, ha', ha]
      simp only [Nat.zero_add, Prod.fst, Prod.snd, nativePositionShellRowsP, nativePositionPlaneOutputDivisor_eq]
      rfl
    dsimp only [Δ, M] at *
    rw [hX, hY, hRad]
    refine h.trans ?_
    rw [add_mul (((3/5 : ℝ≥0∞) + 1/100 + 1/100)) (32*T)]
    exact add_le_add (mul_le_mul' (add_le_add (add_le_add le_rfl (hUnary' Γ₀ (le_max_left ..)))
      (hAct' θ₀ (le_max_left ..) k₀ le_rfl).2) le_rfl) (mul_le_mul' le_rfl hRel)
  induction n with
  | zero => simpa only [Nat.add_zero, pow_zero, one_mul] using hSeed
  | succ n ih =>
    let k := k₀+n
    obtain ⟨_, _, hk⟩ := hSchedule k (by omega)
    have h := hStep κ ρ hκ (hcap.trans (min_le_right ..)) hρ (hGram' Γ₁ (le_max_right ..))
      (hUnary' Γ₁ (le_max_right ..)) i g base k U V z z'
      (hz (k+1)) (hz (k+2)) (congrArg (fun e => e.2.2) hk.symm)
      (hSchedule (k+1) (by omega)) (hDirs (k+1)) (hFinite (k+1) (by omega))
      (hAct' θ₁ (le_max_right ..) (k+1) (by omega)).1 (hAct' θ₁ (le_max_right ..) (k+1) (by omega)).2
    change Δ (k+2) ≤ ENNReal.ofReal (decay (7/8)) * Δ (k+1) at h
    rw [show k₀+1+(n+1) = k+2 by dsimp [k]; omega]
    have hh : Δ (k+1) ≤ ENNReal.ofReal (decay (7/8))^n *
        (((3/5 : ℝ≥0∞) + 1/100 + 1/100) + 32*T) * Δ k₀ := by
      simpa only [k, Nat.add_right_comm] using ih
    exact (h.trans (mul_le_mul' le_rfl hh)).trans_eq (by rw [pow_succ]; ac_rfl)

end TiltedIsing.Impl.Reference.Packet7R1
