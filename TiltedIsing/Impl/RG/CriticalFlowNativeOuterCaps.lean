-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningShellCaps
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartCorrection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Endpoint
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeTrajectory
import Mathlib.Tactic

/-! # Ultraviolet caps on the matched compensated endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Weak51
open scoped ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The scale is the outer engineering scale used by the
UV bounds (Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem outerScale_zero_eq (T : Packet8NativeTrajectoryAt hb hx w d) :
    infraredScale T.outer.shell 0 = T.scale.val := by
  have hs : T.outer.shell.dStar = T.scale := (T.packetOne.chart T.weight T.parameter).1
  rw [infraredScale, pow_zero, div_one, hs]

/-- The marked field starts at half the outer engineering scale
(§5.5.1 [`sec:bulk-sources`]). -/
theorem nativeScale_zero_eq (T : Packet8NativeTrajectoryAt hb hx w d) :
    infraredScale T.native.shell 0 = T.scale.val / 2 := by
  change T.outer.shell.dStar.val / 2 / (2 : ℝ)^0 = _
  have hs : T.outer.shell.dStar = T.scale := (T.packetOne.chart T.weight T.parameter).1
  rw [pow_zero, div_one, hs]

/-- Both the zero-source term of the first marked norm and the matched
counterterm pay the outer input bound. The estimate is on the very
endpoint whose source-dependent contractions define the UV and running
seed (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem outerInput_norm_le_of_markedZero
    (T : Packet8NativeTrajectoryAt hb hx w d) (κ : {u : ℝ // 0 < u})
    {η ρ Y : ℝ} (hη : 0 < η) (hρ : 0 ≤ ρ) (hDegree : ρ ≤ T.degree.val⁻¹) (hd : 0 ≤ d)
    (hScale : T.scale.val ≤ 1) (hSpace : 2 * κ.val * Real.sqrt T.scale.val + η ≤ T.spatialWeight.val)
    (hy : ‖T.parameter.val‖ ≤ Y * d) :
    (T.outerInput.normAt κ.val ρ (infraredScale T.outer.shell 0)) ≤
      ENNReal.ofReal ((16 * (1 + 4 / η^2 + 24 / η^4) * (T.scale.val^2)⁻¹ +
        (6 * ρ^2 + ρ^4) * Y) * d) := by
  have hs : T.outer.shell.dStar = T.scale := (T.packetOne.chart T.weight T.parameter).1
  letI fieldOrder : LinearOrder FieldOccurrence := physicalT2FieldOrder
  have hMark := T.marked
  change firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight 0 ≤ ENNReal.ofReal d at hMark
  rw [firstBulkSourceMarkedNorm_zero] at hMark
  have hAnchor : anchoredKernelNorm (movingFirstStepSignedKernel T.split (T.packetOne.K T.weight)
      T.packetOne.packingSize (T.packetOne.packing T.weight) 1 T.sites T.parameter)
      T.spatialWeight T.fieldWeight ≤ ENNReal.ofReal d := by
    have hZero : (fun S => T.bulk S 0) =
        movingFirstStepSignedKernel T.split (T.packetOne.K T.weight) T.packetOne.packingSize
          (T.packetOne.packing T.weight) 1 T.sites T.parameter := by
      let f (ord : LinearOrder FieldOccurrence) : Finset FieldOccurrence → ℂ :=
        letI order := ord
        movingFirstStepSignedKernel T.split (T.packetOne.K T.weight) T.packetOne.packingSize
          (T.packetOne.packing T.weight) 1 T.sites T.parameter
      have he : (fun S => T.bulk S 0) = f packet8NativeFieldOrder := by
        letI order : LinearOrder FieldOccurrence := packet8NativeFieldOrder
        exact funext (movingFirstStepBulkKernel_zero_index T.split (T.packetOne.K T.weight)
          T.packetOne.packingSize (T.packetOne.packing T.weight) T.sites T.parameter)
      exact he.trans (congrArg f (show packet8NativeFieldOrder = physicalT2FieldOrder from rfl))
    rwa [hZero] at hMark
  have hc : 4 / T.degree.val ≤ T.fieldWeight.val := by
    change 4 / T.degree.val ≤ 16 / T.degree.val
    exact div_le_div_of_nonneg_right (by norm_num) T.degree.property.1.le
  have h := physicalNativeUVOuterInput_norm_le_of_anchored T.split T.packetOne.packingSize
    (T.packetOne.packing T.weight) T.sites (T.packetOne.K T.weight) T.parameter T.outer
    T.spatialWeight T.fieldWeight (physicalT2_nativeSeparated T.outer)
    (hAnchor.trans_lt ENNReal.ofReal_lt_top).ne T.degree κ η ρ d (Y * d)
    (hs.symm ▸ hScale) hη (hs.symm ▸ hSpace) hc hρ hDegree hd hy hAnchor
  change T.outerInput.normAt κ.val ρ T.outer.shell.dStar.val ≤ _ at h
  rw [hs] at h
  rw [outerScale_zero_eq]
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  ring

/-- The outer correction has common integrated, Gram and pinned
bounds on the actual chart. These constants precede
temperature, weight, enumeration and the matched parameter
(Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem outerPairingCaps_of_supportBound (support : ℝ) (hsupport : 0 < support) :
    ∃ cap κ Ci Cg Co : ℝ, 0 < cap ∧ 0 < κ ∧ 0 < Ci ∧ 0 < Cg ∧ 0 < Co ∧
    ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d), T.support = support → T.scale.val ≤ cap →
      let s := infraredScale T.outer.shell 0
      let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
      Nonempty (JetKernelTreeShellControl g κ s Ci Cg) ∧
        ∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2 - b.2) ≤
          Co * s ^ (1 + (a.1.2.order + b.1.2.order)) := by
  obtain ⟨cap, κ, Ci, Cg, Co, _, _, _, hCap, hκ, hCi, hCg, hCo, _, _, _, hPair⟩ :=
    physicalVacuumFirstChange_pairingBudgets_of_supportBound support hsupport
  refine ⟨cap, κ, Ci, Cg, Co, hCap, hκ, hCi, hCg, hCo, ?_⟩
  intro F β x y hb hx w d T hSupport hScale
  exact (hPair T.weight.val (T.packetOne.fast T.weight) rfl
    ((T.packetOne.support_eq T.weight).le.trans_eq hSupport) hScale
    T.parameter T.outer (T.packetOne.chart T.weight T.parameter)).1

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
