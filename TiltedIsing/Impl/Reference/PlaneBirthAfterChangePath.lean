-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthForcedStep
import TiltedIsing.Impl.Reference.MarkedENNRealPathReserve
import TiltedIsing.Impl.Reference.PositionPlaneShellRatio
import Mathlib.Tactic

/-! # Propagating an injected marked difference -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A marked difference injected on or after the birth follows the common
native suffix. The forcing from the ordinary discrepancy retains both
the one-eighth source rate and five-eighths change rate. -/
theorem selectedPositionPlaneBirthTrackOn_markedDifference_le_of_injectedChange
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
      (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I) (χ : Bool) (t h n : ℕ),
      t < h → h ≤ t+n →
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
      let T := nativePositionPlaneTrimConstant κ
      (∀ k, h ≤ t+k → k < n → z (t+k) = nativeStepRatio D g (t+k) ∧ z' (t+k) = nativeStepRatio D g (t+k) ∧
        ‖nativeStepRatio D g (t+k)‖ ≤ 1/201) →
      (∀ k, h ≤ t+k → k < n → ∀ m l q, ((A k).2.directions m l q).length ≤ 2) →
      (∀ k, h ≤ t+k → k ≤ n → ∀ m, M k m (X k m) < ⊤ ∧ M k m (Y k m) < ⊤) →
      (∀ k, h ≤ t+k → k < n → ENNReal.ofReal θ * E k 0 ≤ 1/2 ∧
        64 * ENNReal.ofReal T * ENNReal.ofReal θ * E k 0 ≤ 1/100) →
      ∀ O B I : ℝ, 0 ≤ O → 0 ≤ B → 0 ≤ I →
      M (h-t) 1 (X (h-t) 1 - Y (h-t) 1) ≤ ENNReal.ofReal (I*decay (1/8)^(h-t)) →
      (∀ k, h ≤ t+k → k < n → M k 0 (X k 0 - Y k 0) ≤ ENNReal.ofReal (O*decay (7/8)^(t+k-h))) →
      (∀ k, h ≤ t+k → k < n → E k 1 ≤ ENNReal.ofReal (B*decay (1/8)^k)) →
      M n 1 (X n 1 - Y n 1) ≤
        ENNReal.ofReal ((I + 256*T*θ*B*O / (decay (1/8)*decay (5/8)*(1-decay (1/8)))) *
          decay (1/8)^n * decay (5/8)^(t+n-h)) := by
  obtain ⟨θ, Γ, cap, hθ, hΓ, hcap, hStep⟩ :=
    selectedPositionPlaneBirthTrackOn_difference_forcedStep_of_activity P
  refine ⟨θ, Γ, cap, hθ, hΓ, hcap, ?_⟩
  intro κ ρ hκ hCap hρ hGram hUnary i g L χ t h n ht hn D U V z z' a a' X Y A R M E T hz hDir
    hFin hSmall O B I hO hB hI hInitial hOrd hSource
  let F := 256*T*θ*B*O
  let x (j : ℕ) := M (j-t) 1 (X (j-t) 1 - Y (j-t) 1)
  have hT : 0 ≤ T := nativePositionPlaneTrimConstant_nonneg κ
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have htMax : max t h = h := max_eq_right ht.le
  have hFinX (j : ℕ) (hjt : max t h ≤ j) (hj : j ≤ t+n) : x j < ⊤ := by
    have hk : j-t ≤ n := by omega
    have hTri := nativeJetPlaneFamilyMass_sub_le ((A (j-t)).2.degree 1) κ ρ (R (j-t)) (R (j-t))
      ((A (j-t)).2.directions 1) (X (j-t) 1) 0 (Y (j-t) 1)
    have hTri' : x j ≤ M (j-t) 1 (X (j-t) 1) + M (j-t) 1 (Y (j-t) 1) := by
      rw [sub_zero, zero_sub] at hTri
      simpa only [x, M, nativeJetPlaneFamilyMass, Pi.neg_apply, VectorMeasure.variation_neg] using hTri
    have hjh : h ≤ j := by simpa only [htMax] using hjt
    exact hTri'.trans_lt (ENNReal.add_lt_top.mpr (hFin _ (by omega) hk 1))
  have hInit : x (max t h) ≤ ENNReal.ofReal (I * decay (1/8)^(max t h-t) * decay (5/8)^(max t h-h)) := by
    simpa only [x, htMax, Nat.sub_self h, pow_zero, mul_one] using hInitial
  have hNext (j : ℕ) (hjt : max t h ≤ j) (hj : j < t+n) :
      x (j+1) ≤ ENNReal.ofReal (decay (7/8)) * x j +
        ENNReal.ofReal (F * decay (1/8)^(j-t) * decay (7/8)^(j-h)) := by
    let k := j-t
    have hk : k < n := by omega
    have hjk : t+k = j := by rw [htMax] at hjt; dsimp [k]; omega
    have hNextIndex : j+1-t = k+1 := by rw [htMax] at hjt; dsimp [k]; omega
    have hkPos : 0 < k := by rw [htMax] at hjt; dsimp [k]; omega
    have hkStart : h ≤ t+k := by simpa only [hjk, htMax] using hjt
    obtain ⟨hz₁, hz₂, hr⟩ := hz k hkStart hk
    have step := hStep κ ρ hκ hCap hρ hGram hUnary i g L χ t k U V z z' a a'
      (fun h => (hkPos.ne' h).elim) hz₁ hz₂ hr (hDir k hkStart hk)
      (fun m => (hFin k hkStart hk.le m).1) (fun m => (hFin k hkStart hk.le m).2)
      (hSmall k hkStart hk).1 (hSmall k hkStart hk).2
    unfold x
    rw [hNextIndex]
    refine step.trans (add_le_add le_rfl ?_)
    calc
      _ ≤ 256 * ENNReal.ofReal T * ENNReal.ofReal θ * ENNReal.ofReal (B*decay (1/8)^k) *
          ENNReal.ofReal (O*decay (7/8)^(t+k-h)) :=
        mul_le_mul' (mul_le_mul' le_rfl (hSource k hkStart hk)) (hOrd k hkStart hk)
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat (n := 256),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 256),
          ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hT),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hT) hθ.le),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT) hθ.le)
            (mul_nonneg hB (pow_nonneg (decay_pos (1/8)).le _)))]
        congr 1
        rw [hjk, show j-t = k from rfl]
        dsimp only [F]
        ring
  have h := marked_mass_forced_recursion_le_of_sourcePath_and_changePath t h (t+n)
    (by omega) x hI hF hFinX hInit hNext
  have hEnd : x (t+n) = M n 1 (X n 1 - Y n 1) := by
    unfold x
    rw [show t+n-t = n by omega]
  rw [hEnd, show t+n-t = n by omega] at h
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
