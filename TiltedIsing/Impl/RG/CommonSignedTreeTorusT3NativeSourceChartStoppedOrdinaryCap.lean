-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartStoppedOriginalCap
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartStoppedSampledCap
import Mathlib.Tactic

/-! # One ordinary cap on the matched stopped prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Transfer Weak51
open scoped ENNReal

/-- The physical and sampled inputs on the same matched
trajectory have one linear cap through the stop, given small initial
and local data in both representatives (§5.5.1 [`sec:bulk-sources`]). -/
theorem nativePrepared_stoppedOrdinaryCaps_of_smallHistory
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧
    ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d), T.IsMatched →
    ∀ (J : ℕ) (e : ℝ), 0 ≤ e → e ≤ r →
    let D := T.native
    let A := movingNativeChart T.outer
    let V := T.compensated
    let s := infraredScale D.shell
    V.normAt (Real.sqrt 2 * C.κ) C.ρ (s 0) ≤ ENNReal.ofReal e →
    (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
      C.κ C.ρ (s 0) ≤ ENNReal.ofReal (3 * C.cS * e) →
    (0 < J → SourceRGShellBounds D 0 (Real.sqrt 2 * C.κ) C.c₁ C.cΓ (T.shells 0)) →
    (∀ j ≤ J, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (T.shells j)) →
    (∀ j ≤ J, ‖T.prescription.normalization j - 1‖ ≤ e) →
    (∀ j ≤ J, (T.prescription.localCoefficients j).magnitude ≤ e) →
    ∀ j ≤ J, (PhysicalT2BulkHistory.input A V j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (B * e) ∧
      (sourceRGSourceFreeInput D T.shells T.prescription V j).normAt C.κ C.ρ (s j) ≤
        ENNReal.ofReal (B * e) := by
  obtain ⟨rs, Bs, hrs, hBs, hSample⟩ := sourceRGSourceFreeInput_stoppedCap_of_smallHistory C hC
  let L := C.c₁ / C.cΓ
  let τ := Real.sqrt C.cΓ / C.ρ
  let t := (2 : ℝ)^(-(15/16 : ℝ)) + 4*C.cR*jetKernelOneStepSelfConstant*τ^2
  let A₀ := max 1 (C.cR * (6 + 4 * jetKernelOneStepSelfConstant * τ^2))
  let B₀ := C.CLoc + A₀
  let P := 2*C.cR*L*B₀^2
  have hL : 0 ≤ L := div_nonneg C.c₁_pos.le C.cΓ_pos.le
  have hR : 0 ≤ C.cR := by unfold JetFlowConstants.cR; positivity [C.cS_pos,C.mom₁_pos,C.mom₂_pos]
  have ht : t < 1 := by
    have hSelf := C.self_reserve
    change 4*C.cR*jetKernelOneStepSelfConstant*τ^2 ≤
      (jetFlowDecay - (2 : ℝ)^(-(15/16 : ℝ))) / 2 at hSelf
    have ha : (2 : ℝ)^(-(15/16 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hd : jetFlowDecay < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    dsimp only [t]
    linarith
  have hA₀ : 1 ≤ A₀ := le_max_left _ _
  have hB₀ : 1 ≤ B₀ := hA₀.trans (le_add_of_nonneg_left (by unfold JetFlowConstants.CLoc; positivity))
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  let r := min rs (min (1/96) (min (1 / (L * B₀ + 1)) ((1-t)*A₀ / (P+1))))
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min hrs (lt_min (by norm_num) (lt_min
      (one_div_pos.mpr (by positivity)) (div_pos (mul_pos (sub_pos.mpr ht) (by linarith)) (by positivity))))
  let B := max B₀ Bs
  refine ⟨r, B, hr, hBs.trans_le (le_max_right _ _), ?_⟩
  intro F β x y hb hx w d T hM J e he her D A V s hSeed hTrim hWide hShell hNorm hLocal j hj
  have he96 : e ≤ 1/96 := her.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heCap : e ≤ 1 / (L * B₀ + 1) := her.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have heRec : e ≤ (1-t)*A₀ / (P+1) := her.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hb : C.CLoc * e + A₀ * e = B₀ * e := (add_mul _ _ _).symm
  have hSmall : L * (B₀ * e) ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < L * B₀ + 1 by positivity)).mp heCap
    rw [← mul_assoc, mul_comm]
    nlinarith only [h, he]
  have hFirst : C.cR * ((6 + 4*jetKernelOneStepSelfConstant*τ^2) * e) ≤ A₀ * e := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) he
  have hRec : t * (A₀ * e) + 2*C.cR*L*(B₀*e)^2 ≤ A₀ * e := by
    have h := (le_div_iff₀ (show 0 < P + 1 by positivity)).mp heRec
    have hPrice : P * e ≤ (1-t)*A₀ := by nlinarith only [h, he]
    have hh := mul_le_mul_of_nonneg_right hPrice he
    dsimp only [P] at hh
    nlinarith only [hh]
  have hPhys := T.nativePrepared_stoppedOriginalCap_of_localBounds hM C hC J
    he (mul_nonneg (by linarith : 0 ≤ A₀) he) he he96
    (le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left he hB₀) hL) hSmall)
    (by rw [hb]; exact hSmall) hFirst (by rw [hb]; exact hRec) hSeed hWide
    (fun k hk => hShell k hk.le) (fun k hk => hNorm k hk.le) hLocal j hj
  have hBulk := hSample D T.shells T.prescription V J e e he le_rfl
    (her.trans (min_le_left _ _)) hTrim hShell hNorm hLocal j hj
  refine ⟨hPhys.trans (ENNReal.ofReal_le_ofReal ?_), hBulk.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [hb, max_eq_right (le_mul_of_one_le_left he hB₀)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) he
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) he

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
