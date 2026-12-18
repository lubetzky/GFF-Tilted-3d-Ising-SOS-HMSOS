-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthBeforeChangePath
public import TiltedIsing.Impl.Reference.PlaneTerminalPathReadout
import Mathlib.Tactic

/-! # Terminal observation of an ordinary change before the birth -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The boundary and earlier ordinary marks retain both path reserves
in the normalized terminal rows. -/
theorem selectedPositionPlaneBirthTrackOn_terminalRows_le_of_earlierOrdinaryChange
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 20*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
    ∃ C > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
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
      let row (V : NativePositionWords (A n).2) (l : NativePositionLocalLabel 1) :=
        nativePositionPlaneMarkedContactRow (A n).2 (nativePositionShellGeometryP D g (t+n))
          (nativeDivisor D g (t+n)) V l
      let out := nativeSourceUnitAtomAmplitude D g (t+n+1)
      let T := nativePositionPlaneTrimConstant κ
      (∀ k < n, z (t+k) = nativeStepRatio D g (t+k) ∧ z' (t+k) = nativeStepRatio D g (t+k) ∧
        ‖nativeStepRatio D g (t+k)‖ ≤ 1/201) →
      ‖nativeStepRatio D g (t+n)‖ ≤ 1/201 → ‖nativeStepRatio D g (t+n+1)‖ ≤ 1/201 →
      (∀ k ≤ n, ∀ m l q, ((A k).2.directions m l q).length ≤ 2) →
      (∀ k ≤ n, ∀ m, M k m (X k m) < ⊤ ∧ M k m (Y k m) < ⊤) →
      (∀ k ≤ n, ENNReal.ofReal θ * E k 0 ≤ 1/2 ∧
        64 * ENNReal.ofReal T * ENNReal.ofReal θ * E k 0 ≤ 1/100) →
      ∀ O B : ℝ, 0 ≤ O → 0 ≤ B →
      (∀ k ≤ n, M k 0 (X k 0 - Y k 0) ≤ ENNReal.ofReal (O*decay (7/8)^(t+k-h))) →
      (∀ k ≤ n, E k 1 ≤ ENNReal.ofReal (B*decay (1/8)^k)) →
      ∀ l : NativePositionLocalLabel 1,
      (∑' τ, ‖row (X n) l τ / out - row (Y n) l τ / out‖ₑ) ≤
        ENNReal.ofReal (C*B*O*decay (1/8)^n*decay (5/8)^(t+n-h)) := by
  obtain ⟨θp, Γp, capP, hθp, hΓp, hCapP, hPath⟩ :=
    selectedPositionPlaneBirthTrackOn_markedDifference_le_of_earlierOrdinaryChange P
  obtain ⟨θr, Γr, capR, hθr, _, hCapR, hRead⟩ :=
    selectedPositionPlaneMarkedContactRow_readout_le_of_pathMass P
  let θ := max θp (2*θr)
  let Γ := max Γp Γr
  refine ⟨θ, Γ, min capP capR, hθp.trans_le (le_max_left ..),
    hΓp.trans (le_max_left ..), lt_min hCapP hCapR, ?_⟩
  intro κ ρ hκ hCap hρ hWidth hUnary
  have hW (G : ℝ) (hG : G ≤ Γ) : 20*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hWidth
  have hWP : 16*Real.sqrt Γp ≤ ρ := by linarith [hW Γp (le_max_left ..), Real.sqrt_nonneg Γp]
  have hT := nativePositionPlaneTrimConstant_nonneg κ
  have hUnaryP : ENNReal.ofReal (512*Γp/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hUnary
    gcongr
    exact le_max_left ..
  obtain ⟨C, hC, hObserve⟩ := hRead κ ρ hκ (hCap.trans (min_le_right ..)) hρ (hW Γr (le_max_right ..))
  let T := nativePositionPlaneTrimConstant κ
  let F := 256*T*θp / (decay (1/8)*decay (5/8)*(1-decay (1/8)))
  have hq := decay_pos (1/8)
  have hr := decay_pos (5/8)
  have hr' := decay_pos (7/8)
  have hF : 0 ≤ F := by
    have hGap : 0 ≤ 1 - decay (1/8) := sub_nonneg.mpr (decay_lt_one (by norm_num)).le
    dsimp only [F]
    positivity
  refine ⟨C*(F+1), by positivity, ?_⟩
  intro i g L χ t h n ht D U V z z' a X Y A R M E row out T' hz hz₀ hz₁ hDirs hFin hAct
    O B hO hB hOrd hSource l
  have hActP (k : ℕ) (hk : k < n) :
      ENNReal.ofReal θp * E k 0 ≤ 1/2 ∧
        64 * ENNReal.ofReal T' * ENNReal.ofReal θp * E k 0 ≤ 1/100 := by
    have hθ : ENNReal.ofReal θp ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (le_max_left ..)
    exact ⟨(mul_le_mul' hθ le_rfl).trans (hAct k hk.le).1,
      (mul_le_mul' (mul_le_mul' le_rfl hθ) le_rfl).trans (hAct k hk.le).2⟩
  have hMax (m : Fin 2) : M n m (X n m) ≤ E n m ∧ M n m (Y n m) ≤ E n m :=
    ⟨ENNReal.tsum_le_tsum (fun _ => le_max_left ..),
      ENNReal.tsum_le_tsum (fun _ => le_max_right ..)⟩
  have hActR : ENNReal.ofReal θr * (M n 0 (X n 0) + M n 0 (Y n 0)) ≤ 1/2 := by
    refine ((mul_le_mul' le_rfl (add_le_add (hMax 0).1 (hMax 0).2))).trans ?_
    rw [← two_mul, ← mul_assoc, mul_comm (ENNReal.ofReal θr), ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num)]
    simpa only [ENNReal.ofReal_ofNat] using
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right θp (2*θr))) le_rfl).trans (hAct n le_rfl).1
  have hMarked := hPath κ ρ hκ (hCap.trans (min_le_left ..)) hρ hWP hUnaryP i g L χ t h n ht
    U V z z' a hz (fun k hk => hDirs k hk.le) hFin hActP O B hO hB
    (fun k hk => hOrd k hk.le) (fun k hk => hSource k hk.le)
  have hMarked' : M n 1 (X n 1 - Y n 1) ≤
      ENNReal.ofReal (F*B*O*decay (1/8)^n*decay (5/8)^(t+n-h)) := by
    refine hMarked.trans_eq (congrArg ENNReal.ofReal ?_)
    dsimp only [F, T, T']
    ring
  have hRate : decay (7/8)^(t+n-h) ≤ decay (5/8)^(t+n-h) :=
    pow_le_pow_left₀ (decay_pos _).le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : -(7/8 : ℝ) ≤ -(5/8))) _
  have hProduct : M n 1 (Y n 1) * M n 0 (X n 0 - Y n 0) ≤
      ENNReal.ofReal (B*O*decay (1/8)^n*decay (5/8)^(t+n-h)) := by
    calc
      _ ≤ ENNReal.ofReal (B*decay (1/8)^n) * ENNReal.ofReal (O*decay (7/8)^(t+n-h)) :=
        mul_le_mul' ((hMax 1).2.trans (hSource n le_rfl)) (hOrd n le_rfl)
      _ ≤ ENNReal.ofReal (B*decay (1/8)^n) * ENNReal.ofReal (O*decay (5/8)^(t+n-h)) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRate hO))
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  refine (hObserve i g (t+n) hz₀ hz₁ (A n).2 (X n) (Y n) (hDirs n le_rfl)
    (hFin n le_rfl) hActR l).trans ?_
  calc
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (F*B*O*decay (1/8)^n*decay (5/8)^(t+n-h)) +
        ENNReal.ofReal (B*O*decay (1/8)^n*decay (5/8)^(t+n-h))) :=
      mul_le_mul' le_rfl (add_le_add hMarked' hProduct)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC.le]
      congr 1
      ring

end TiltedIsing.Impl.Reference.Packet7R1
