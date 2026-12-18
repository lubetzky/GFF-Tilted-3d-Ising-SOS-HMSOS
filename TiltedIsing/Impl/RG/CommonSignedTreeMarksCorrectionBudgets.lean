-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsPhysicalUVOuterJoined
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # The ordinary input to the cutoff correction -/

public section

namespace TiltedIsing.Impl.RG.P188

open Lozenge Packet3 Weak51 Filter
open scoped ENNReal NNReal

local instance p188CorrectionFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Weak51.Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The compensated empty word of the selected cutoff correction has joined
mass of order (d_β) at every admissible choice of the correction weights.
The constant uses the fixed initial scale and the linear matching bound. -/
theorem outerInput_joined_le_of_matching
    (T : Packet8NativeTrajectoryAt hb hx w d) (κ : Pos) (η b M : ℝ)
    (hs : T.scale.val ≤ 1) (hη : 0 < η)
    (hmargin : 2 * κ.val * Real.sqrt T.scale.val + η ≤ T.spatialWeight.val)
    (hb₀ : 0 ≤ b) (hbε : b ≤ T.degree.val⁻¹) (hd : 0 ≤ d)
    (hM : physicalChartParameterNorm T.parameter.val ≤ M * d) :
    wickJoinedNormAt T.outerInput κ.val b T.scale.val ≤
      ENNReal.ofReal
        ((16 * (1 + 4 / η^2 + 24 / η^4) * (T.scale.val^2)⁻¹ +
          (6 * b^2 + b^4) * M) * d) := by
  have hScale : T.outer.shell.dStar.val = T.scale.val :=
    congrArg Subtype.val (T.packetOne.chart T.weight T.parameter).1
  have hRaw : anchoredKernelNorm
      (movingFirstStepSignedKernel T.split (T.packetOne.K T.weight) T.packetOne.packingSize
        (T.packetOne.packing T.weight) 1 T.sites T.parameter) T.spatialWeight T.fieldWeight ≤
        ENNReal.ofReal d := by
    have h := T.marked
    change firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight 0 ≤ _ at h
    rw [firstBulkSourceMarkedNorm_zero] at h
    simp only [Packet8NativeTrajectoryAt.bulk, movingFirstStepBulkKernel_zero_index] at h
    exact h
  have hcoord (u v z : ℝ) :
      u ≤ Real.sqrt (u^2 + v^2 + z^2) := by
    by_cases hu : 0 ≤ u
    · exact (Real.sqrt_sq hu).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg v, sq_nonneg z]))
    · exact (le_of_not_ge hu).trans (Real.sqrt_nonneg _)
  have hy : ‖T.parameter.val‖ ≤ M * d := by
    apply le_trans _ hM
    simp only [Prod.norm_def, max_le_iff, physicalChartParameterNorm]
    refine ⟨hcoord _ _ _, ?_, ?_⟩
    · simpa only [add_comm, add_left_comm, add_assoc] using
        hcoord (‖T.parameter.val.2.1‖) (‖T.parameter.val.1‖) (‖T.parameter.val.2.2‖)
    · simpa only [add_comm, add_left_comm, add_assoc] using
        hcoord (‖T.parameter.val.2.2‖) (‖T.parameter.val.1‖) (‖T.parameter.val.2.1‖)
  have hc : 4 / T.degree.val ≤ T.fieldWeight.val :=
    div_le_div_of_nonneg_right (by norm_num) T.degree.property.1.le
  have hOuter := physicalNativeUVOuterInput_joined_le_of_anchored T.split
    T.packetOne.packingSize (T.packetOne.packing T.weight) T.sites
    (T.packetOne.K T.weight) T.parameter T.outer T.spatialWeight T.fieldWeight
    (physicalT2_nativeSeparated T.outer) (hRaw.trans_lt ENNReal.ofReal_lt_top).ne
    T.degree κ η b d (M * d) (hScale ▸ hs) hη (hScale ▸ hmargin) hc hb₀ hbε hd hy hRaw
  change wickJoinedNormAt T.outerInput κ.val b T.outer.shell.dStar.val ≤ _ at hOuter
  rw [hScale] at hOuter
  convert hOuter using 2 <;> ring

/-- One correction-pairing budget applies to every trajectory selected
under the scale cap. The rate and both Gram and line constants precede
the scale and temperature. -/
theorem correctionPairingBudgets (support : Pos) :
    ∃ (cap κ Ci Cg Co : Pos), ∀ {W : CoefficientRgCompactLiquidWeightSet}
      (S : Selection F W support), S.s.val ≤ cap.val →
      Along S fun _ T =>
        let s := infraredScale T.outer.shell 0
        Nonempty (JetKernelTreeShellControl (pairing T) κ.val s Ci.val Cg.val) ∧
          ∀ a b : JetLeg × Pt, ‖(pairing T).value a b‖ *
            jetKernelOneStepLineWeight κ.val s (a.2 - b.2) ≤
            Co.val * s^(1 + (a.1.2.order + b.1.2.order)) := by
  obtain ⟨cap, κ, Ci, Cg, Co, _, _, _, hcap, hκ, hCi, hCg, hCo, _, _, _, hPair⟩ :=
    physicalVacuumFirstChange_pairingBudgets_of_supportBound support.val support.property
  refine ⟨⟨cap,hcap⟩, ⟨κ,hκ⟩, ⟨Ci,hCi⟩, ⟨Cg,hCg⟩, ⟨Co,hCo⟩, ?_⟩
  intro W S hS
  exact Eventually.of_forall fun β h t i sites =>
    (hPair i.val (S.P.fast i) rfl (S.P.support_eq i).le hS
      (S.pick β h t i sites).1.val (S.P.O i (S.pick β h t i sites).1.val)
      (S.P.chart i (S.pick β h t i sites).1.val)).1

/-- At any admissible correction weights, the compensated empty word
has arbitrarily small joined activity for large temperature parameter.
The positive-radius marked seed is small on one common subdisc. -/
theorem correctionActivity_of_packet4
    {W : CoefficientRgCompactLiquidWeightSet} {support κF : Pos}
    (S : Selection F W support) {R : ℝ≥0} (hR : 0 < R) (hPacket : Packet4 S κF R)
    (κ : Pos) (η b X : ℝ) (hX : 0 < X) (hs : S.s.val ≤ 1) (hη : 0 < η)
    (hmargin : 2 * κ.val * Real.sqrt S.s.val + η ≤ S.a.val)
    (hb₀ : 0 ≤ b) (hbε : b ≤ S.ε.val⁻¹) :
    ∃ (A : Pos) (r : ℝ≥0), 0 < r ∧ r ≤ R ∧
      Along S fun d T =>
        wickJoinedNormAt T.outerInput κ.val b T.scale.val ≤ ENNReal.ofReal (A.val * d) ∧
        A.val * d ≤ X ∧
        ∀ ρ : ℝ≥0, ρ ≤ r →
          firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight ρ ≤ ENNReal.ofReal X := by
  obtain ⟨M, _, _, _, hPacket⟩ := hPacket.2
  let A : Pos :=
    ⟨16 * (1 + 4 / η^2 + 24 / η^4) * (S.s.val^2)⁻¹ + (6 * b^2 + b^4) * M.val,
      by positivity [S.s.property, M.property]⟩
  let r₀ : ℝ≥0 := ⟨X / (2 * S.B.val), by positivity [S.B.property]⟩
  have hr₀ : 0 < r₀ := by
    exact_mod_cast (div_pos hX (mul_pos (by norm_num : (0 : ℝ) < 2) S.B.property))
  let r := min R r₀
  have hSmall := (tendsto_order.1 (firstBulkRate_tendsto_zero S.B.val S.q.val S.q.property)).2
    (min (X / A.val) (X / 2)) (lt_min (div_pos hX A.property) (half_pos hX))
  refine ⟨A, r, lt_min hR hr₀, min_le_left _ _, ?_⟩
  filter_upwards [hPacket, hSmall] with β hP hCold
  intro h t i sites
  let d := coefficientRgMovingScale S.B.val S.q.val β
  let T := run S β h t i sites
  have hd : 0 ≤ d := mul_nonneg S.B.property.le (Real.exp_pos _).le
  have hJoined := outerInput_joined_le_of_matching T κ η b M.val hs hη hmargin hb₀ hbε hd
    (hP h t i sites).2.1
  have hCold₂ := hCold.le.trans (min_le_right (X / A.val) (X / 2))
  have hColdA : A.val * d ≤ X := by
    rw [mul_comm]
    exact (le_div_iff₀ A.property).mp (hCold.le.trans (min_le_left _ _))
  refine ⟨hJoined, hColdA, fun ρ hρ => ?_⟩
  have hρR := hρ.trans (min_le_left R r₀)
  have hρ₀ : (ρ : ℝ) ≤ X / (2 * S.B.val) := by
    exact_mod_cast (hρ.trans (min_le_right R r₀))
  have hProd := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) S.B.property)).mp hρ₀
  obtain ⟨_, _, _, _, _, hSeed⟩ := hP h t i sites
  refine (hSeed.1 ρ hρR).trans (ENNReal.ofReal_le_ofReal ?_)
  change d + S.B.val * ρ.val ≤ X
  change d ≤ X / 2 at hCold₂
  have hBρ : S.B.val * ρ.val ≤ X / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ = ρ.val * (2 * S.B.val) := by ring
      _ ≤ X := hProd
  linarith only [hCold₂, hBρ]

end TiltedIsing.Impl.RG.P188
