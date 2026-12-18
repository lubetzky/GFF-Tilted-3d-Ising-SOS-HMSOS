-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartStoppedOrdinaryCap
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkReserve
import TiltedIsing.Impl.RG.JetKernelInitialTrimBound
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import TiltedIsing.Impl.Transfer.LastModeMovingCommonTrim
import Mathlib.Tactic

/-! # Initial sampling for the stopped ordinary bounds -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Transfer Weak51
open scoped ENNReal

/-- The larger compensated UV norm pays the initial trim and supplies
the original seed bound. Both histories have one receiving cap through the
stop, given the local and shell estimates on the same matched history. -/
theorem nativePrepared_stoppedOrdinaryCaps_of_seedReserve :
    ∃ κmax > (0 : ℝ), ∀ (C : JetFlowConstants),
    @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C → C.κ ≤ κmax →
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧
    ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d), T.IsMatched →
    ∀ (J : ℕ) (e : ℝ), 0 ≤ e → e ≤ r →
    let D := T.native
    let A := movingNativeChart T.outer
    let V := T.compensated
    let s := infraredScale D.shell
    V.normAt (2 * C.κ) (2 * C.ρ) (s 0) ≤ ENNReal.ofReal e →
    (0 < J → SourceRGShellBounds D 0 (Real.sqrt 2 * C.κ) C.c₁ C.cΓ (T.shells 0)) →
    (∀ j ≤ J, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (T.shells j)) →
    (∀ j ≤ J, ‖T.prescription.normalization j - 1‖ ≤ e) →
    (∀ j ≤ J, (T.prescription.localCoefficients j).magnitude ≤ e) →
    ∀ j ≤ J, (PhysicalT2BulkHistory.input A V j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (B * e) ∧
      (sourceRGSourceFreeInput D T.shells T.prescription V j).normAt C.κ C.ρ (s j) ≤
        ENNReal.ofReal (B * e) := by
  obtain ⟨cI, κmax, hcI, hκmax, hTrim⟩ :=
    @JetKernel.trim_initialMomentNorm_le lastMode_commonF54SamplingKernel
  refine ⟨κmax, hκmax, ?_⟩
  intro C hC hκ
  obtain ⟨M, hM, hMoment⟩ := physicalT2_initialMomentNorm_le_reserve C.κ C.κ_pos
  obtain ⟨r, B, hr, hB, hCaps⟩ := nativePrepared_stoppedOrdinaryCaps_of_smallHistory C hC
  let L := max 1 (cI * M / C.cS)
  have hL : 1 ≤ L := le_max_left _ _
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hPrice : cI * M ≤ C.cS * L := by
    rw [mul_comm C.cS]
    exact (div_le_iff₀ C.cS_pos).mp (le_max_right _ _)
  refine ⟨r / L, B * L, div_pos hr hLpos, mul_pos hB hLpos, ?_⟩
  intro F β x y hb hx w d T hMatched J e he her D A V s hSeed hWide hShell hNorm hLocal
  have hs : 0 < s 0 := div_pos D.shell.dStar.property (by positivity)
  have hρ : 0 ≤ C.ρ := zero_le_one.trans C.rho_ge_one
  have heL : e ≤ L * e := le_mul_of_one_le_left he hL
  have hSeed₀ : V.normAt (Real.sqrt 2 * C.κ) C.ρ (s 0) ≤ ENNReal.ofReal (L * e) := by
    have hκle : Real.sqrt 2 * C.κ ≤ 2 * C.κ :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) C.κ_pos.le
    exact (V.normAt_le_of_spatialWeight_le hs.le hκle).trans
      ((V.normAt_le_of_degreeWeight_le hs.le hρ (by linarith)).trans
        (hSeed.trans (ENNReal.ofReal_le_ofReal heL)))
  have hValid : @JetSamplingKernel.Valid lastMode_commonF54SamplingKernel D.shell 0 :=
    (lastMode_commonF54SamplingKernel_eq_on_chart D 0).2.2.mpr (jetF54SamplingKernel_valid D 0)
  have hSeedTrim : (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
      C.κ C.ρ (s 0) ≤ ENNReal.ofReal (3 * C.cS * (L * e)) := by
    rw [← lastMode_commonF54Trim_eq_on_chart]
    calc
      _ ≤ ENNReal.ofReal (3 * cI) * V.initialMomentNorm C.κ C.ρ (s 0) :=
        hTrim C.κ C.κ_pos.le hκ D.shell 0 hValid C.ρ D.shell.p V
      _ ≤ ENNReal.ofReal (3 * cI) * (ENNReal.ofReal M * ENNReal.ofReal e) :=
        mul_le_mul_right ((hMoment V C.ρ (s 0) hρ hs).trans (mul_le_mul_right hSeed _)) _
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * cI)]
        apply ENNReal.ofReal_le_ofReal
        calc
          3 * cI * (M * e) = (3 * (cI * M)) * e := by ring
          _ ≤ (3 * (C.cS * L)) * e :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPrice (by norm_num)) he
          _ = _ := by ring
  have h := hCaps T hMatched J (L * e) (mul_nonneg hLpos.le he)
    (by simpa only [mul_comm L e] using (le_div_iff₀ hLpos).mp her)
    hSeed₀ hSeedTrim hWide hShell (fun j hj => (hNorm j hj).trans heL)
    (fun j hj => (hLocal j hj).trans heL)
  simpa only [mul_assoc] using h

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
