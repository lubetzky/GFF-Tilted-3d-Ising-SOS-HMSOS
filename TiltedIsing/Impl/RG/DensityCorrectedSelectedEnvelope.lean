-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCorrectedSpatialReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Entry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSelection
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The corrected spatial reserve on the stopped density selection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped NNReal ENNReal

/-- The existing correction-shell bounds give a corrected germ at the
density spatial reserve of the same stopped packet. -/
theorem s8Stopped_correctedAtDensityWeight_of_selectedGuards
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {S : S8Selection F W} {p M B : P188.Pos} {R : ℝ≥0}
    (hG : S8SelectedReceiverGuards S p)
    (P : P188.Selection F W S.support)
    (hs : P.s = S.s) (hb : P.b = S.b) (hPacket : HEq P.P S.P) (hε : P.ε = S.ε)
    (ha : P.a = S.A)
    (hSpace : 4 * S.κ.val * Real.sqrt S.s.val ≤ S.A.val)
    (hR : 0 < R) (hSeed : P188.Along P fun d T =>
      physicalChartParameterNorm T.parameter.val ≤ M.val * d ∧
      firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight R ≤ ENNReal.ofReal B.val) :
    let a : P188.Pos := ⟨S.κ.val * Real.sqrt S.s.val / 8, by positivity [S.κ.property, S.s.property]⟩
    ∃ (K : P188.Pos) (r : ℝ≥0), 0 < r ∧ r ≤ R ∧
      P188.Along P fun _ T => P188.Corrected T a ⟨1, one_pos⟩ K r := by
  intro a
  have hProd : 0 ≤ S.κ.val * Real.sqrt S.s.val := by positivity [S.κ.property]
  have ha' : a.val ≤ P.a.val / 2 := by
    change S.κ.val * Real.sqrt S.s.val / 8 ≤ P.a.val / 2
    rw [ha]
    linarith only [hSpace, hProd]
  have hsqrt : Real.sqrt (Real.sqrt 2) ≤ 2 := by
    calc
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (Real.sqrt_le_iff.mpr (by norm_num))
      _ = 2 := by norm_num
  have hRate : 2 * a.val * Real.sqrt (Real.sqrt 2) ≤ (S.κ.val / 2) * Real.sqrt P.s.val := by
    change 2 * (S.κ.val * Real.sqrt S.s.val / 8) * Real.sqrt (Real.sqrt 2) ≤ _
    rw [hs]
    calc
      _ ≤ 2 * (S.κ.val * Real.sqrt S.s.val / 8) * 2 :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity [S.κ.property])
      _ = _ := by ring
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
  refine P188.correctedAlong_of_boundedSeed_atSpatialWeight P (κG := S.κ)
    (Ci := ⟨Ci, hCi⟩) (Cg := ⟨Cg, hCg⟩) (Co := ⟨max 1 Cp, by positivity⟩)
    (D := D) hR hSeed (by simpa only [hs] using hG.scale_le_one) a ha' hRate hD (by simp [D]) ?_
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

end TiltedIsing.Impl.RG.Packet3
