-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedOrdinaryPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedDivisor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedMultiplier
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkReserve
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorPropagation

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Packet3 Weak51
open scoped ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The ordinary input bounds and the matched outgoing divisor give finite
normalized actions and remainders in both representatives through the stop. -/
theorem nativeOrdinaryFiniteness_of_stoppedInputBounds
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    (C : JetFlowConstants) (J : ℕ) :
    let D := T.native
    let A := movingNativeChart T.outer
    let V := T.compensated
    let s := infraredScale D.shell
    let input := PhysicalT2BulkHistory.input A V
    let bulk := sourceRGSourceFreeInput D T.shells T.prescription V
    let K := PhysicalT2BulkHistory.normalized A V
    let L := coefficientRgSampledIntegratedKernel D T.shells T.prescription V
    letI : JetSamplingKernel := jetF54SamplingKernel D
    V.FiniteAt C.κ C.ρ (s 0) →
    (∀ j < J, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (T.shells j) ∧
      |T.normalization.z (j + 1)| ≤ 1 / 192) →
    (∀ j ≤ J, ∃ b ≥ 0, C.c₁ / C.cΓ * b ≤ 1 ∧
      (input j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal b ∧
      (bulk j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal b) →
    ∀ j ≤ J, (K j).FiniteAt C.κ C.ρ (s j) ∧ (L j).FiniteAt C.κ C.ρ (s j) ∧
      ((K j).trim D.shell j).FiniteAt C.κ C.ρ (s j) ∧
      ((L j).trim D.shell j).FiniteAt C.κ C.ρ (s j) := by
  intro D A V s input bulk K L hV hShell hBound j hj
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  have hTrim (B : JetKernel D.shell.p) (a : JetLocalCoefficients)
      (h : ((JetKernel.localize D.shell.p (s j) a).add B).FiniteAt C.κ C.ρ (s j)) :
      B.FiniteAt C.κ C.ρ (s j) := by
    have hAdd := h.add ((JetKernel.localize_finiteAt D.shell.p C.κ C.ρ (s j) a).smul (-1))
      (show 0 ≤ s j from (div_pos D.shell.dStar.property (by positivity)).le)
    convert hAdd using 1
    apply JetKernel.ext_value
    funext n b q
    simp only [JetKernel.add, JetKernel.smul]
    ring
  have hbTrim : ((L j).trim D.shell j).FiniteAt C.κ C.ρ (s j) := by
    obtain ⟨b, _, _, _, h⟩ := hBound j hj
    have hF : (bulk j).FiniteAt C.κ C.ρ (s j) := h.trans_lt ENNReal.ofReal_lt_top
    change (sourceRGSampledSourceFreeInput D T.shells T.prescription V j).FiniteAt _ _ _ at hF
    rw [sourceRGSampledSourceFreeInput_eq_add_trim] at hF
    exact hTrim _ _ hF
  cases j with
  | zero => exact ⟨hV, hV, hbTrim, hbTrim⟩
  | succ j =>
    obtain ⟨gBound, hz⟩ := hShell j (Nat.lt_of_succ_le hj)
    obtain ⟨b, hb₀, hbSmall, hIn, hBulk⟩ := hBound j (Nat.le_of_succ_le hj)
    obtain ⟨_, hNear, hReserve, _⟩ := T.nativeState_degreeReserves_of_smallRatio
      hM C (le_refl C.cΓ) j hz
    let ζ := PhysicalT2BulkHistory.divisor A V j
    have hζ : ‖ζ - 1‖ ≤ 1 / 96 := hNear.trans (by norm_num)
    have hg : PhysicalT2BulkHistory.shells A V j = T.shells j := by
      have h := T.nativeChartHybridMultiplier_eq_shells hM j
      cases j <;> exact h
    have hPhysical : SourceRGShellBounds D j C.κ C.c₁ C.cΓ
        (PhysicalT2BulkHistory.shells A V j) := hg ▸ gBound
    have hK : (K (j + 1)).FiniteAt C.κ C.ρ (s (j + 1)) := by
      change ((PhysicalT2BulkHistory.raw A V j).normalize ζ).FiniteAt _ _ _
      erw [PhysicalT2BulkHistory.raw_eq A V j]
      exact (physicalT2_normalizedStep_norm_le D (PhysicalT2BulkHistory.shells A V)
        j (input j) ζ (zero_lt_one.trans_le C.rho_ge_one) hPhysical hζ hReserve hb₀ hbSmall hIn).trans_lt
          ENNReal.ofReal_lt_top
    have hDiv : ζ = T.prescription.normalization j := T.nativeState_divisor_eq_prescription hM j
    rw [hDiv] at hζ
    change (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 at hReserve
    rw [hDiv] at hReserve
    have hL := coefficientRgSampledIntegratedKernel_finiteAt_succ_of_inputBound D T.shells
      T.prescription V j (zero_lt_one.trans_le C.rho_ge_one) gBound hζ hReserve hb₀ hbSmall hBulk
    have hKT : ((K (j + 1)).trim D.shell (j + 1)).FiniteAt C.κ C.ρ (s (j + 1)) := by
      obtain ⟨b', _, _, h, _⟩ := hBound (j + 1) hj
      have hF : (PhysicalT2BulkHistory.input A V (j + 1)).FiniteAt C.κ C.ρ (s (j + 1)) :=
        h.trans_lt ENNReal.ofReal_lt_top
      erw [PhysicalT2BulkHistory.input_succ A V j] at hF
      exact hTrim _ _ hF
    exact ⟨hK, hL, hKT, hbTrim⟩

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
