-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Entry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import TiltedIsing.Impl.RG.CommonSignedTreeMarksEstimateFromSeed
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Receiver
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSelection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGrid
import TiltedIsing.Impl.Transfer.CoefficientRgWeakSanity
import all TiltedIsing.Impl.RG.CriticalFlowColdMatching
import Mathlib.Analysis.Complex.ExponentialBounds

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped NNReal ENNReal

local instance boundedSeedFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The stopped selector supplies the outer pairing and degree caps for the
 estimate on a run carrying the marked seed budget. -/
theorem s8Stopped_packet3Estimate_of_boundedSeed_and_selectedGuards
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {S : S8Selection F W} {p M B : P188.Pos} {R : ℝ≥0}
    (hG : S8SelectedReceiverGuards S p)
    (P : P188.Selection F W S.support)
    (hs : P.s = S.s) (hb : P.b = S.b) (hPacket : HEq P.P S.P) (hε : P.ε = S.ε)
    (hR : 0 < R) (hSeed : P188.Along P fun d T =>
      physicalChartParameterNorm T.parameter.val ≤ M.val * d ∧
      firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R ≤ ENNReal.ofReal B.val) :
    P188.Packet3Estimate P ⟨1, one_pos⟩ R := by
  obtain ⟨Ci, Cg, Cp, hCi, hCg, hGram, hShell⟩ := hG.correctionShell
  let D : P188.Pos := ⟨4 * max 1 (Real.sqrt Cg), by positivity⟩
  have hDegree : 2 ≤ S.ε.val⁻¹ := by
    exact S.rho.trans hG.degree_le
  have hSqrt : Real.sqrt Cg ≤ S.ε.val⁻¹ / 16 := by
    linarith [hG.degree_le]
  have hMax : max 1 (Real.sqrt Cg) ≤ S.ε.val⁻¹ / 2 :=
    max_le (by linarith) (by linarith)
  have hD : 2 * D.val * Real.exp 1 ≤ 16 / P.ε.val := by
    rw [hε, div_eq_mul_inv]
    change 2 * (4 * max 1 (Real.sqrt Cg)) * Real.exp 1 ≤ 16 * S.ε.val⁻¹
    calc
      _ ≤ 2 * (4 * max 1 (Real.sqrt Cg)) * 3 :=
        mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (by positivity)
      _ ≤ _ := by linarith
  refine P188.packet3Estimate_of_boundedSeed P (κG := S.κ)
    (Ci := ⟨Ci, hCi⟩) (Cg := ⟨Cg, hCg⟩) (Co := ⟨max 1 Cp, by positivity⟩)
    (D := D) hR hSeed (by simpa only [hs] using hG.scale_le_one) hD (by simp [D]) ?_
  cases P with
  | mk eps s b packet a B q start cold pick =>
    dsimp only at hs hb hPacket
    subst s b
    have hp := eq_of_heq hPacket
    subst packet
    exact Eventually.of_forall fun β h ξ i sites => by
      let O := S.P.O i (pick β h ξ i sites).1.val
      have hr : 0 ≤ infraredScale O.shell 0 :=
        div_nonneg O.shell.dStar.property.le (by positivity)
      obtain ⟨hTree, hPoint⟩ := hShell i (pick β h ξ i sites).1.val
      refine ⟨hTree, fun u v => (hPoint u v).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (le_max_right 1 Cp) (pow_nonneg hr _)

/-- Apply the uniform marked radius at a receiving frame of the selected run.
The matched parameter and the site enumeration come from that run. -/
theorem s8Stopped_packet3Estimate_of_positiveMarkedRadius
    {F : Family} (hF : Admissible F) {W : CoefficientRgCompactLiquidWeightSet}
    {S : S8Selection F W} {p : P188.Pos}
    (hG : S8SelectedReceiverGuards S p) (hMarked : S8SelectedPositiveMarkedRadius S)
    (P : P188.Selection F W S.support)
    (hs : P.s = S.s) (hb : P.b = S.b) (hPacket : HEq P.P S.P) (hε : P.ε = S.ε)
    (ha : P.a = S.A) (hB : P.B = S.Cd) (hq : P.q = S.cd)
    (hSize : P188.Along P fun d T => ‖T.parameter.val‖ ≤ S.Y * d) :
    ∃ R : ℝ≥0, 0 < R ∧ P188.Packet3Estimate P ⟨1, one_pos⟩ R := by
  obtain ⟨R, B, hR, hBfin, hMarked⟩ := hMarked
  let M : P188.Pos := ⟨3 * S.Y + 1, by linarith only [S.yNonneg]⟩
  let C : P188.Pos := ⟨B.toReal + 1, by positivity⟩
  refine ⟨R, hR, s8Stopped_packet3Estimate_of_boundedSeed_and_selectedGuards
    (M := M) (B := C) hG P hs hb hPacket hε hR ?_⟩
  obtain ⟨N, _, hReceiver⟩ := s8NativeSectionReceiver_afterFloor_of_selectedGuards S p 0 hG
  have hTori : ∀ᶠ β : ℝ in atTop,
      ∀ ξ : F.K, ∃ T : RGTorusShape, T ∈ (F.D.slice β).tori ∧ N ≤ T.scale := by
    by_cases hK : F.K.Nonempty
    · filter_upwards [eventually_exists_torus_ge_scale hF.1 hK hF.2.2.2] with β hβ
      exact fun _ => hβ N
    · exact Eventually.of_forall fun _ ξ => (hK ⟨ξ.val, ξ.property⟩).elim
  cases P with
  | mk eps s b packet a B' q start cold pick =>
    dsimp only at hs hb hPacket hε ha hB hq
    subst s b eps a B' q
    have hp := eq_of_heq hPacket
    subst packet
    filter_upwards [hSize, hMarked, hTori, hReceiver N le_rfl] with β hSize hMarked hTori hAt
    intro h ξ i sites
    let v := pick β h ξ i sites
    have hy : ‖v.1.val.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β := hSize h ξ i sites
    have hw : S8MarkedAt (S := S) (cold β h) ξ i v.1.val sites :=
      v.1.property.trans_lt ENNReal.ofReal_lt_top
    obtain ⟨L, hL, hN⟩ := hTori ξ
    have hShape : rgTorusShapeNorm L ≤ S.H.val :=
      ((F.D.slice β).bounded_shape L hL).trans ((F.D.shapeConstant_bound β (cold β h)).trans S.shape)
    obtain ⟨G, hTwist⟩ := physicalT3_exists_grid_of_twist L (fun _ => 1)
    have hUnit : IsUnitTwist G.twist :=
      hTwist.symm ▸ (show IsUnitTwist (fun _ => 1) from ⟨rfl, norm_one, norm_one⟩)
    obtain ⟨frame, hf, hyf, m, ix, _⟩ :=
      hAt (cold β h) ξ i v.1.val sites hy hw hL hN hShape G hUnit
    let x : S8SelectorPoint S N β :=
      ⟨cold β h, ξ, i, v.1.val, hy, sites, L, hL, hN, hShape, G, hUnit, frame, hf, hyf, m, ix⟩
    have hNorm := packetFour_chartNorm_le_three_norm v.1.val.val
    refine ⟨hNorm.trans ((mul_le_mul_of_nonneg_left hy (by norm_num)).trans ?_),
      (hMarked x).trans ?_⟩
    · dsimp only [M]
      have hd : 0 ≤ coefficientRgMovingScale S.Cd S.cd β := by
        unfold coefficientRgMovingScale
        positivity [S.Cd.property]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd
    · rw [← ENNReal.ofReal_toReal hBfin.ne]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

end TiltedIsing.Impl.RG.Packet3
