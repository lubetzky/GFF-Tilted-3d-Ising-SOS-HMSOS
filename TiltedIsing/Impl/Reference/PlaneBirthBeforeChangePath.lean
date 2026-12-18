-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthForcedStep
import TiltedIsing.Impl.Reference.MarkedENNRealPathReserve
import TiltedIsing.Impl.Reference.PositionPlaneShellRatio
import Mathlib.Tactic

/-! # Propagating a change at or before a common birth -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- An ordinary change made before a common birth forces the signed marked
difference with the one-eighth source price and the five-eighths change
price. This includes a change of the ordinary boundary at shell zero. -/
theorem selectedPositionPlaneBirthTrackOn_markedDifference_le_of_earlierOrdinaryChange
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
      (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I) (χ : Bool) (t h n : ℕ),
      h ≤ t →
      let D := packet7C3SelectedChart P i
      ∀ (U V : ∀ j, NativePositionWords (L j).2) (z z' : ℕ → ℂ) (a : ℂ),
      let X := nativePositionPlaneBirthTrackOn L D χ t U z a
      let Y := nativePositionPlaneBirthTrackOn L D χ t V z' a
      let A := nativePositionPlaneBirthLabelsOn L χ t
      let R (k : ℕ) := ((2 : ℝ)^(t+k))⁻¹
      let M (k : ℕ) (m : Fin 2) :=
        nativeJetPlaneFamilyMass (m := m.val) ((A k).2.degree m) κ ρ (R k) (R k) ((A k).2.directions m)
      let E (k : ℕ) (m : Fin 2) := ∑' l, max
        (nativePositionPlaneLabelMass κ ρ (R k) ((A k).2.directions m l) (X k m l))
        (nativePositionPlaneLabelMass κ ρ (R k) ((A k).2.directions m l) (Y k m l))
      let T := nativePositionPlaneTrimConstant κ
      (∀ k < n, z (t+k) = nativeStepRatio D g (t+k) ∧ z' (t+k) = nativeStepRatio D g (t+k) ∧
        ‖nativeStepRatio D g (t+k)‖ ≤ 1/201) →
      (∀ k < n, ∀ m l q, ((A k).2.directions m l q).length ≤ 2) →
      (∀ k ≤ n, ∀ m, M k m (X k m) < ⊤ ∧ M k m (Y k m) < ⊤) →
      (∀ k < n, ENNReal.ofReal θ * E k 0 ≤ 1/2 ∧
        64 * ENNReal.ofReal T * ENNReal.ofReal θ * E k 0 ≤ 1/100) →
      ∀ O B : ℝ, 0 ≤ O → 0 ≤ B →
      (∀ k < n, M k 0 (X k 0 - Y k 0) ≤ ENNReal.ofReal (O*decay (7/8)^(t+k-h))) →
      (∀ k < n, E k 1 ≤ ENNReal.ofReal (B*decay (1/8)^k)) →
      M n 1 (X n 1 - Y n 1) ≤
        ENNReal.ofReal ((256*T*θ*B*O / (decay (1/8)*decay (5/8)*(1-decay (1/8)))) *
          decay (1/8)^n * decay (5/8)^(t+n-h)) := by
  obtain ⟨θ, Γ, cap, hθ, hΓ, hcap, hStep⟩ :=
    selectedPositionPlaneBirthTrackOn_difference_forcedStep_of_activity P
  refine ⟨θ, Γ, cap, hθ, hΓ, hcap, ?_⟩
  intro κ ρ hκ hCap hρ hGram hUnary i g L χ t h n ht D U V z z' a X Y A R M E T hz hDir
    hFin hSmall O B hO hB hOrd hSource
  let F := 256*T*θ*B*O
  let x (j : ℕ) := M (j-t) 1 (X (j-t) 1 - Y (j-t) 1)
  have hT : 0 ≤ T := nativePositionPlaneTrimConstant_nonneg κ
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have htMax : max t h = t := max_eq_left ht
  have hFinX (j : ℕ) (hjt : max t h ≤ j) (hj : j ≤ t+n) : x j < ⊤ := by
    have hk : j-t ≤ n := by omega
    have hTri := nativeJetPlaneFamilyMass_sub_le ((A (j-t)).2.degree 1) κ ρ (R (j-t)) (R (j-t))
      ((A (j-t)).2.directions 1) (X (j-t) 1) 0 (Y (j-t) 1)
    have hTri' : x j ≤ M (j-t) 1 (X (j-t) 1) + M (j-t) 1 (Y (j-t) 1) := by
      rw [sub_zero, zero_sub] at hTri
      simpa only [x, M, nativeJetPlaneFamilyMass, Pi.neg_apply, VectorMeasure.variation_neg] using hTri
    exact hTri'.trans_lt (ENNReal.add_lt_top.mpr (hFin _ hk 1))
  have hInit : x (max t h) ≤ ENNReal.ofReal (0 * decay (1/8)^(max t h-t) * decay (5/8)^(max t h-h)) := by
    have hAtom : X 0 1 = Y 0 1 := rfl
    have hZero : x t = 0 := by
      unfold x
      rw [Nat.sub_self, hAtom, sub_self]
      simp [M, nativeJetPlaneFamilyMass]
    rw [htMax, hZero]
    exact zero_le
  have hNext (j : ℕ) (hjt : max t h ≤ j) (hj : j < t+n) :
      x (j+1) ≤ ENNReal.ofReal (decay (7/8)) * x j +
        ENNReal.ofReal (F * decay (1/8)^(j-t) * decay (7/8)^(j-h)) := by
    let k := j-t
    have hk : k < n := by omega
    have hjk : t+k = j := by rw [htMax] at hjt; dsimp [k]; omega
    have hNextIndex : j+1-t = k+1 := by rw [htMax] at hjt; dsimp [k]; omega
    obtain ⟨hz₁, hz₂, hr⟩ := hz k hk
    have step := hStep κ ρ hκ hCap hρ hGram hUnary i g L χ t k U V z z' a a
      (fun _ => rfl) hz₁ hz₂ hr (hDir k hk) (fun m => (hFin k hk.le m).1)
      (fun m => (hFin k hk.le m).2) (hSmall k hk).1 (hSmall k hk).2
    unfold x
    rw [hNextIndex]
    refine step.trans (add_le_add le_rfl ?_)
    calc
      _ ≤ 256 * ENNReal.ofReal T * ENNReal.ofReal θ * ENNReal.ofReal (B*decay (1/8)^k) *
          ENNReal.ofReal (O*decay (7/8)^(t+k-h)) :=
        mul_le_mul' (mul_le_mul' le_rfl (hSource k hk)) (hOrd k hk)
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
    (by omega) x (le_refl (0 : ℝ)) hF hFinX hInit hNext
  have hEnd : x (t+n) = M n 1 (X n 1 - Y n 1) := by
    unfold x
    rw [show t+n-t = n by omega]
  rw [hEnd, zero_add, show t+n-t = n by omega] at h
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
