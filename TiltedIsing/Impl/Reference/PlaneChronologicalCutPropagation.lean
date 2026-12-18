-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneInjectedMarkReadout
import Mathlib.Tactic

/-! # Propagation from the shell immediately after a chronological cut -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Advance the injected estimate by one shell and propagate to the common
terminal. The fixed inverse factors account for this one-shell offset. -/
theorem selectedPositionPlaneBirthTrackOn_terminalRows_le_of_chronologicalCut
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 20*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
    ∃ C > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
      (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I) (χ : Bool) (t h n : ℕ),
      t ≤ h → h < t+n →
      let D := packet7C3SelectedChart P i
      ∀ (U V : ∀ j, NativePositionWords (L j).2) (z z' : ℕ → ℂ) (a a' : ℂ),
      let X := nativePositionPlaneBirthTrackOn L D χ t U z a
      let Y := nativePositionPlaneBirthTrackOn L D χ t V z' a'
      let A := nativePositionPlaneBirthLabelsOn L χ t
      let R (k : ℕ) := ((2 : ℝ)^(t+k))⁻¹
      let M (k : ℕ) (m : Fin 2) :=
        nativeJetPlaneFamilyMass (m := m.val) ((A k).2.degree m) κ ρ (R k) (R k) ((A k).2.directions m)
      let E (k : ℕ) (m : Fin 2) := ∑' l, max
        (nativePositionPlaneLabelMass κ ρ (R k) ((A k).2.directions m l) (X k m l))
        (nativePositionPlaneLabelMass κ ρ (R k) ((A k).2.directions m l) (Y k m l))
      let row (V : NativePositionWords (A n).2) (l : NativePositionLocalLabel 1) :=
        nativePositionPlaneMarkedContactRow (A n).2 (nativePositionShellGeometryP D g (t+n))
          (nativeDivisor D g (t+n)) V l
      let out := nativeSourceUnitAtomAmplitude D g (t+n+1)
      let T := nativePositionPlaneTrimConstant κ
      (∀ k, h < t+k → k < n → z (t+k) = nativeStepRatio D g (t+k) ∧ z' (t+k) = nativeStepRatio D g (t+k) ∧
        ‖nativeStepRatio D g (t+k)‖ ≤ 1/201) →
      ‖nativeStepRatio D g (t+n)‖ ≤ 1/201 → ‖nativeStepRatio D g (t+n+1)‖ ≤ 1/201 →
      (∀ k, h < t+k → k ≤ n → ∀ m l q, ((A k).2.directions m l q).length ≤ 2) →
      (∀ k, h < t+k → k ≤ n → ∀ m, M k m (X k m) < ⊤ ∧ M k m (Y k m) < ⊤) →
      (∀ k, h < t+k → k ≤ n → ENNReal.ofReal θ * E k 0 ≤ 1/2 ∧
        64 * ENNReal.ofReal T * ENNReal.ofReal θ * E k 0 ≤ 1/100) →
      ∀ O B I : ℝ, 0 ≤ O → 0 ≤ B → 0 ≤ I →
      M (h-t+1) 1 (X (h-t+1) 1 - Y (h-t+1) 1) ≤
        ENNReal.ofReal (I*decay (1/2)^h*decay (1/8)^(h-t)) →
      (∀ k, h < t+k → k ≤ n → M k 0 (X k 0 - Y k 0) ≤ ENNReal.ofReal (O*decay (1/2)^h*decay (7/8)^(t+k-h))) →
      (∀ k, h < t+k → k ≤ n → E k 1 ≤ ENNReal.ofReal (B*decay (1/8)^k)) →
      ∀ l : NativePositionLocalLabel 1,
      (∑' τ, ‖row (X n) l τ / out - row (Y n) l τ / out‖ₑ) ≤
        ENNReal.ofReal (C*(I/decay (1/8)+B*O)/decay (5/8)*decay (1/8)^n*(decay (5/8)^(t+n-h)*decay (1/2)^h)) := by
  obtain ⟨θ, Γ, cap, hθ, hΓ, hCap, hObserve⟩ :=
    selectedPositionPlaneBirthTrackOn_terminalRows_le_of_injectedChange P
  refine ⟨θ, Γ, cap, hθ, hΓ, hCap, ?_⟩
  intro κ ρ hκ hcap hρ hWidth hUnary
  obtain ⟨C, hC, hRead⟩ := hObserve κ ρ hκ hcap hρ hWidth hUnary
  refine ⟨C, hC, ?_⟩
  intro i g L χ t h n ht hh D U V z z' a a' X Y A R M E row out T hz hz₀ hz₁ hDirs hFin hAct
    O B I hO hB hI hInit hOrd hSource l
  let I' := I*decay (1/2)^h/decay (1/8)
  let O' := O*decay (1/2)^h
  have hq := decay_pos (1/8)
  have hr := decay_pos (5/8)
  have hs := decay_pos (1/2)
  have hLag : h+1-t = h-t+1 := by omega
  have hInit' : M (h+1-t) 1 (X (h+1-t) 1 - Y (h+1-t) 1) ≤
      ENNReal.ofReal (I'*decay (1/8)^(h+1-t)) := by
    rw [hLag]
    refine hInit.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [pow_succ]
    dsimp only [I']
    field_simp [hq.ne']
  have hOrd' (k : ℕ) (hk : h+1 ≤ t+k) (hkn : k ≤ n) :
      M k 0 (X k 0 - Y k 0) ≤ ENNReal.ofReal (O'*decay (7/8)^(t+k-(h+1))) := by
    refine (hOrd k hk hkn).trans (ENNReal.ofReal_le_ofReal ?_)
    have he : t+k-h = t+k-(h+1)+1 := by omega
    rw [he, pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg (decay_pos _).le _)
      (decay_lt_one (by norm_num)).le) (mul_nonneg hO (pow_nonneg hs.le _))
  refine (hRead i g L χ t (h+1) n (by omega) (by omega) U V z z' a a' hz hz₀ hz₁ hDirs hFin hAct
    O' B I' (by dsimp [O']; positivity) hB (by dsimp [I']; positivity) hInit' hOrd' hSource l).trans_eq ?_
  congr 1
  have he : t+n-h = t+n-(h+1)+1 := by omega
  rw [he, pow_succ]
  dsimp only [O', I']
  field_simp [hq.ne', hr.ne']

end TiltedIsing.Impl.Reference.Packet7R1
