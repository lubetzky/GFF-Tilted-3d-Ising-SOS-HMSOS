-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgMarkedEnhancedBudget

import Mathlib.Tactic

/-!
# Rate bookkeeping for the HMSOS marked insertion on the RG carrier

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. For a torus carrying a pattern of size at least `B_β` (the only tori on which the
fat clauses of (W) are not vacuous), the torus entropy term `C/n` is absorbed (`n ≥ c √B_β`), the
damping `ζ` beats four times the fat exponent, and the budget `ζ + 2a + E + 2 log B / B` is at most
the recorded error `ε_rec` (the displayed `hfinal` of `hmsosRgSixClassRecord_tailOverlap`).
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
noncomputable section
open scoped Classical

theorem hmsosRg_rateData
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (hcut : hmsosRgMarkedThreshold K hK ≤ β)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori) (W : RGTorusPattern T)
    (hWsize : historyBudget β ≤ (rgTorusPatternSize W : ℝ)) :
    4 * ((hmsosRgAdmissible K hK).epsilon β +
        (hmsosRgAdmissible K hK).shapeConstant / (T.scale : ℝ)) ≤
      hmsosRgMarkedDamping K hK β ∧
    hmsosRgMarkedDamping K hK β + 2 * hmsosRgMarkedActivityMajorant K hK β +
      (hmsosRgSixClassCountRate
        (hmsosRgSixClassRecordCountData K hK).C
        (hmsosRgSixClassRecordCountData K hK).c
        hmsosRgSixClassConstant
        (hmsosRgSixClassRecordCountData K hK).beta₁ β +
          (hmsosRgAdmissible K hK).shapeConstant / (T.scale : ℝ)) +
      2 * (Real.log (historyBudget β) / historyBudget β) ≤
      hmsosRgSixClassRecordEpsilon K hK β := by
  classical
  let D := hmsosRgAdmissible K hK
  let A := D.c₀ * Real.rpow β (2 / 5)
  let ζ := hmsosRgMarkedDamping K hK β
  have hgood := hmsosRgMarkedThreshold_spec K hK β hcut
  rcases hgood with ⟨_, hBexp, hζpos, hζ1, hthinHalf, hthinA, htail,
    hinv, hrateNonneg, haNonneg, herr⟩
  have hβpos : 0 < β := D.beta_positive β hβ
  have hξ : () ∈ D.parameterRange := by simp [D, hmsosRgAdmissible, hmsosRgAssemble]
  have hfatBudget : D.fatSize β = historyBudget β := by
    simp [D, hmsosRgAdmissible, hmsosRgAssemble]
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg D.c₀_pos.le (Real.rpow_nonneg hβpos.le _)
  have hcorr := hmsosRgSixClassRecord_shapeEntropy_le K hK β hβ T hT W hWsize
  have hcorr' : D.shapeConstant / (T.scale : ℝ) ≤
      D.shapeConstant * Real.sqrt (hmsosRgMarkedSizeConstant K hK) /
        Real.sqrt (historyBudget β) := by simpa [D] using hcorr
  have hEρ : D.epsilon β + D.shapeConstant / (T.scale : ℝ) ≤
      hmsosRgMarkedRate K hK β := by
    change D.epsilon β + D.shapeConstant / (T.scale : ℝ) ≤
      D.epsilon β + D.shapeConstant * Real.sqrt
        (hmsosRgMarkedSizeConstant K hK) / Real.sqrt (historyBudget β)
    nlinarith [hcorr']
  have hεζ : 4 * (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) ≤ ζ := by
    calc
      4 * (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) ≤
          4 * hmsosRgMarkedRate K hK β :=
        mul_le_mul_of_nonneg_left hEρ (by norm_num)
      _ ≤ 4 * hmsosRgMarkedRate K hK β +
          (Real.sqrt (historyBudget β))⁻¹ :=
        le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = ζ := by simp [ζ, hmsosRgMarkedDamping, markedDamping,
        hmsosRgMarkedRate]
  let E := hmsosRgSixClassCountRate
      (hmsosRgSixClassRecordCountData K hK).C
      (hmsosRgSixClassRecordCountData K hK).c
      hmsosRgSixClassConstant
      (hmsosRgSixClassRecordCountData K hK).beta₁ β + D.shapeConstant / (T.scale : ℝ)
  have hE : 0 ≤ E := by
    dsimp [E]
    have hrate : 0 ≤ hmsosRgSixClassCountRate
      (hmsosRgSixClassRecordCountData K hK).C
      (hmsosRgSixClassRecordCountData K hK).c hmsosRgSixClassConstant
      (hmsosRgSixClassRecordCountData K hK).beta₁ β := by
      unfold hmsosRgSixClassCountRate
      split_ifs <;> first | exact Real.log_nonneg (by norm_num) | exact abs_nonneg _
    exact add_nonneg hrate (div_nonneg D.shapeConstant_pos.le
      (Nat.cast_nonneg _))
  have hlog : 0 ≤ Real.log (historyBudget β) / historyBudget β := by
    have hBpos : 0 < historyBudget β := by unfold historyBudget; positivity
    apply div_nonneg
    · apply Real.log_nonneg
      have hBone : 1 ≤ historyBudget β := by
        calc
          (1 : ℝ) ≤ 2 := by norm_num
          _ ≤ Real.exp 1 := Real.exp_one_gt_two.le
          _ ≤ historyBudget β := hBexp
      exact hBone
    · exact hBpos.le
  have hbasebound : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β +
      (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) +
      2 * (Real.log (historyBudget β) / historyBudget β) ≤
      hmsosRgMarkedEpsilon K hK β := by
    have hh : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β +
        (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) +
        2 * (Real.log (historyBudget β) / historyBudget β) ≤
      hmsosRgMarkedCollectionError K hK β +
        Real.log (historyBudget β) / historyBudget β := by
      rw [hfatBudget] at *
      change 4 * hmsosRgMarkedRate K hK β +
        (Real.sqrt (historyBudget β))⁻¹ +
        2 * hmsosRgMarkedActivityMajorant K hK β +
        (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) +
        2 * (Real.log (historyBudget β) / historyBudget β) ≤
        markedCollectionError (hmsosRgMarkedRate K hK)
        (hmsosRgMarkedActivityMajorant K hK) β +
          Real.log (historyBudget β) / historyBudget β +
          Real.log (historyBudget β) / historyBudget β
      dsimp [markedCollectionError, markedDamping]
      nlinarith [hEρ]
    have herr' : 0 ≤ hmsosRgMarkedCollectionError K hK β := herr
    rw [hmsosRgMarkedEpsilon, if_pos hcut, abs_of_nonneg herr']
    exact hh.trans (le_add_of_nonneg_right
      (inv_nonneg.mpr (Real.sqrt_nonneg (historyBudget β))))
  have hfinal : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β +
      E + 2 * (Real.log (historyBudget β) / historyBudget β) ≤
      hmsosRgSixClassRecordEpsilon K hK β := by
    have hfatErr := hmsosRgSixClassRecordFatError_nonneg β hβpos
    have hh : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β + E +
        2 * (Real.log (historyBudget β) / historyBudget β) ≤
      hmsosRgMarkedEpsilon K hK β +
        hmsosRgSixClassCountRate
          (hmsosRgSixClassRecordCountData K hK).C
          (hmsosRgSixClassRecordCountData K hK).c hmsosRgSixClassConstant
          (hmsosRgSixClassRecordCountData K hK).beta₁ β := by
      dsimp [E]
      have heps : 0 ≤ D.epsilon β := (D.epsilon_pos β hβ).le
      have hbaseNoEps : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β +
          D.shapeConstant / (T.scale : ℝ) +
          2 * (Real.log (historyBudget β) / historyBudget β) ≤
          hmsosRgMarkedEpsilon K hK β := by
        nlinarith [hbasebound, heps]
      nlinarith [hbaseNoEps]
    rw [hmsosRgSixClassRecordEpsilon, if_neg (not_lt_of_ge hcut)]
    nlinarith [hh, hfatErr]
  exact ⟨hεζ, hfinal⟩

end
end TiltedIsing.Impl.RG
end
